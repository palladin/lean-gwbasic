import GWBasic.Proofs.Text.Expression.PopType

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment Cursor)
open Spec (Code spaces Datum)
open Control.Reference (keep)
open Control.Path (more nextRegs)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs : Code} {last : Nat} {a n : Nat} {c : Char} {v : Datum} {k : Success}
  {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

/-! A missing ')' is a syntax error even when the operand of a
numeric conversion is a string. The order of tests is observable. -/

section
open Interactive.Entry (compared compared_eq get_compared)

def group (b : UInt8) := b = 40 ∨ b = 2 ∨ b = 4 ∨ b = 8

def closingPC (b : UInt8) (v : Datum) (c : UInt8) : Int64 :=
  if c ≠ 41 then textpc%L.syntax
  else if isString v && b != 40 then textpc%L.typeMismatch else textpc%L.numericPop_16

verify_text L.numericPop_16 .. L.numericPop_24

theorem closeNumber {c : UInt8} (ch : s.get .X1 = CPU.widen c) :
    ∃ t, Frame s t [] ∧ Path 2 textpc%L.numericPop_8 s
      (if c ≠ 41 then textpc%L.syntax else textpc%L.numericPop_16) t := by
  let a := compared s .X1 41
  have p := (Path.step (textstep%L.numericPop_8 s)).add (Path.step (textstep%L.numericPop_12 a))
  have eq : (!a.equal) = true ↔ c ≠ 41 := by
    simp only [a,compared_eq,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 41))
  simp only [eq] at p
  exact ⟨a,Frame.refl.cmp,p⟩

theorem closeString {c : UInt8} {str : String} (ch : s.get .X1 = CPU.widen c)
    (op : s.get .X8 = CPU.widen b) :
    ∃ t, Frame s t [] ∧ Path 8 textpc%L.popOperator_52 s (closingPC b (.str str) c) t := by
  let a := compared s .X1 41
  have p := (Path.step (textstep%L.popOperator_52 s)).add (Path.step (textstep%L.popOperator_56 a))
  have eq : (!a.equal) = true ↔ c ≠ 41 := by
    simp only [a,compared_eq,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 41))
  unfold closingPC
  by_cases test : c ≠ 41
  · rw [ite_eq_left (eq.mpr test)] at p
    rw [ite_eq_left test]
    exact ⟨a,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp test)] at p
  rw [ite_eq_right test]
  let d := compared a .X8 40
  have q := (p.add (Path.step (textstep%L.popOperator_60 a))).add (Path.step (textstep%L.popOperator_64 d))
  have tag : (!d.equal) = true ↔ b ≠ 40 := by
    simp only [d,a,compared_eq,get_compared,op,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 40))
  by_cases plain : b = 40
  · subst b
    rw [ite_eq_right (mt tag.mp (by simp))] at q
    have r := (q.add (Path.step (textstep%L.numericPop d))).add (Path.step (textstep%L.numericPop_4
      (compared d .X8 45)))
    have neq : (compared d .X8 45).equal ≠ true := by
      simp only [d,a,compared_eq,get_compared,op];decide
    rw [ite_eq_right neq] at r
    obtain ⟨t,fr,run⟩ := closeNumber (s := compared d .X8 45) (c := c) (by exact ch)
    rw [ite_eq_right test] at run
    exact ⟨t,Frame.refl.cmp.cmp.cmp.trans fr,r.add run⟩
  · rw [ite_eq_left (tag.mpr plain)] at q
    simp only [isString,Bool.true_and,bne_iff_ne,ite_eq_left plain]
    exact ⟨d,Frame.refl.cmp.cmp,q.extend (by decide)⟩

end

/-! Restore the caller's stack. A valid closing parenthesis advances
the input before the optional conversion. -/

theorem check (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (tag : group b) (done : Incoming.priority (head xs) = 39)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs (closingPC b v (head xs)) t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+67) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,q,a,hi,before,out,op,x⟩ := popped h val (.group tag done) (gas+8)
  have path : ∃ t, Frame q t [] ∧ Path 8 (popPC b v) q (closingPC b v (head xs)) t := by
    have facts : b ≠ 43 ∧ b ≠ 45 := by rcases tag with rfl|rfl|rfl|rfl <;> decide
    rw [popPC,ite_eq_right facts.1,ite_eq_right facts.2]
    cases v with
    | str str => exact closeString before.cursor.head op
    | num v =>
      obtain ⟨t,fr,run⟩ := closeNumber (c := head xs) before.cursor.head
      exact ⟨t,fr,run.extend (by decide)⟩
  obtain ⟨t,ft,run⟩ := path
  obtain ⟨j,rfl⟩ := splitGas i 8
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk run j
  exact ⟨g,t,u,by omega,before.move ft last kept,out.keep ft kept,
    (ft.reg _ (by decide)).trans op,x.trans y⟩

def dest (b : UInt8) : Int64 := if b = 40 then textpc%L.atomEnd else textpc%L.numericPop_28

theorem eat (h : Top w env shadow r loc lines last dst st n (.char ')'::xs) textpc%L.numericPop_16 s m)
    (val : ValueAt st.floor n s m.data v) (op : s.get .X8 = CPU.widen b) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n (spaces xs) (dest b) t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+2+Temps.skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have tokens := h.input.toTail.toTokens.tail
  have cur : Cursor last (41::packed xs) s := h.cursor
  obtain ⟨q,a,fq,atQ,look,k,x⟩ := h.machine.next (dst := textpc%L.numericPop_20)
    tokens cur (textstep%L.numericPop_16 _) (gas+2)
  have tag := (fq.reg _ (by decide)).trans op
  let t := Interactive.Entry.compared q .X8 40
  have eq : t.equal = true ↔ b = 40 := by
    simp only [t,Interactive.Entry.compared_eq,tag,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 40)
  have path := (more (gas := 1) (textstep%L.numericPop_20 q)).trans
    (more (gas := 0) (textstep%L.numericPop_24 t))
  simp only [eq] at path
  obtain ⟨u,last,k',y⟩ := atQ.path path gas
  have ft : Frame s t nextRegs := fq.cmp
  have := used.shorter
  have top := h.advance ft last (.upper (k.trans k')) input (keep look (Frame.refl (rs := [])).cmp)
    (by have := h.capacity;omega)
  exact ⟨t,u,top,val.keep ft (k.trans k'),tag,x.trans y⟩

end Stack
end GWBasic.Proofs.Text.Expression
