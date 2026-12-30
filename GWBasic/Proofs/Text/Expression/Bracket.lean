import GWBasic.Proofs.Text.Expression.Closing

/-! Restore the caller's stack. A valid closing parenthesis advances
the input before the optional conversion. -/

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
