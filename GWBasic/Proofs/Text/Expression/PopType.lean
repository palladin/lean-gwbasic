import GWBasic.Proofs.Text.Expression.Unwind

/-! The positive sign is an identity for both types. The negative
sign changes only a number. Other tags require a closing parenthesis. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

open Interactive.Entry (compared compared_ge compared_eq get_compared read_compared read_put)

verify_text L.popOperator_28 .. L.popOperator_64
verify_text L.numericPop .. L.numericPop_12

def isString : Datum → Bool
  | .num _ => false
  | .str _ => true

theorem typed (val : Returned s d v) : (s.get .X15 == 1) = isString v := by
  cases val with
  | str tag _ => rw [tag];rfl
  | num h =>
    rw [h.width_eq]
    unfold isString
    cases Spec.Value.kind _ <;> rfl

def popPC (b : UInt8) (v : Datum) : Int64 :=
  if b = 43 then textpc%L.atomEnd
  else if b = 45 then if isString v then textpc%L.atomEnd else textpc%L.negate
  else if isString v then textpc%L.popOperator_52 else textpc%L.numericPop_8

theorem popPath (val : Returned s d v) (op : s.get .X8 = CPU.widen b) :
    ∃ t, Frame s t [] ∧ Path 6 textpc%L.popOperator_28 s (popPC b v) t := by
  let a := compared s .X8 43
  have p := (Path.step (textstep%L.popOperator_28 s)).add (Path.step (textstep%L.popOperator_32 a))
  have eq : a.equal = true ↔ b = 43 := by
    simp only [a,compared_eq,op,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 43)
  unfold popPC
  by_cases plus : b = 43
  · rw [ite_eq_left (eq.mpr plus)] at p
    rw [ite_eq_left plus]
    exact ⟨a,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp plus)] at p
  rw [ite_eq_right plus]
  let q := compared a .X15 1
  have bits : q.equal = isString v := by rw [←typed val];rfl
  have f := (p.add (Path.step (textstep%L.popOperator_36 a))).add (Path.step (textstep%L.popOperator_40 q))
  let t := compared q .X8 45
  have minus : t.equal = true ↔ b = 45 := by
    simp only [t,q,a,compared_eq,get_compared,op,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 45)
  cases test : isString v with
  | true =>
    rw [bits,test,ite_eq_right (by decide : (!true) ≠ true)] at f
    have path := (f.add (Path.step (textstep%L.popOperator_44 q))).add (Path.step (textstep%L.popOperator_48 t))
    simp only [minus] at path
    exact ⟨t,Frame.refl.cmp.cmp.cmp,path⟩
  | false =>
    rw [bits,test,ite_eq_left (by decide : (!false) = true)] at f
    have path := (f.add (Path.step (textstep%L.numericPop q))).add (Path.step (textstep%L.numericPop_4 t))
    simp only [minus] at path
    exact ⟨t,Frame.refl.cmp.cmp.cmp,path⟩

theorem popped (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.atomReady s m)
    (val : ValueAt st.floor n s m.data v) (test : Closes b xs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs (popPC b v) t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+59) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,q,a,hi,before,out,tag,x⟩ := unwind h val test (gas+6)
  obtain ⟨t,ft,path⟩ := popPath out.result tag
  obtain ⟨j,rfl⟩ := splitGas i 6
  obtain ⟨g,u,le,last,kept,y⟩ := before.machine.walk path j
  exact ⟨g,t,u,by omega,before.move ft last kept,out.keep ft kept,
    (ft.reg _ (by decide)).trans tag,x.trans y⟩

end Stack

end GWBasic.Proofs.Text.Expression
