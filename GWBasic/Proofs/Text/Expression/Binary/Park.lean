import GWBasic.Proofs.Text.Expression.Binary.Reduce
import GWBasic.Proofs.Interactive.Addition.Operands

/-! Keep the right operand in registers while the left operand is reloaded. -/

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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


open Interactive.Entry.Arithmetic (Other)

inductive Right (a n : Nat) (s : CPU.State) (d : MachineData) : Datum → Prop where
  | num {z : Spec.Value} (held : Other s z) : Right a n s d (.num z)
  | str {str : String} (tag : s.get .X5 = 1) (slot : StringAt d (s.get .X16) str)
      (bound : a ≤ (s.get .X16).toNat ∧ (s.get .X16).toNat < n) :
      Right a n s d (.str str)

theorem Right.keep {rs : List XReg} {e : MachineData}
    (h : Right a n s d right) (fr : Frame s t rs) (upper : CPU.PreservesUpper d e)
    (same : ∀ r ∈ [XReg.X3,.X5,.X7,.X16], r ∉ rs := by decide) : Right a n t e right := by
  cases h with
  | num held => exact .num (held.frame fr same)
  | str tag slot bound =>
    apply Right.str ((fr.reg _ (same _ (by decide))).trans tag)
    · rw [fr.reg _ (same _ (by decide))]; exact slot.keep upper
    · rw [fr.reg _ (same _ (by decide))]; exact bound

verify_text L.sumReduce .. L.sumReduce_12

theorem park (val : ValueAt a n s d right) (gas : Nat) :
    ∃ t, exec (gas+4) textpc%L.sumReduce s = exec gas textpc%L.sumReduce_16 t ∧
      Frame s t [.X3,.X5,.X7,.X16] ∧ Right a n t d right := by
  rw [silent (textstep%L.sumReduce _),
    silent (textstep%L.sumReduce_4 _),
    silent (textstep%L.sumReduce_8 _),
    silent (textstep%L.sumReduce_12 _)]
  simp only [get_put,reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  cases val.result with
  | str tag slot =>
    apply Right.str
    · simp [get_put,tag]
    · simp only [get_put,ite_true]; exact slot
    · simp only [get_put,ite_true]; exact val.slot _ rfl
  | @num v h =>
    refine .num ⟨?_,?_,?_,?_⟩
    · simp [get_put,h.1]
    · simp [get_put,h.width_eq]
    · intro non
      simp only [get_put,reduceCtorEq,ite_false,ite_true]
      cases v with
      | integer => exact False.elim (non rfl)
      | single | double => exact Interactive.Entry.Packed.Number.exponent h.2
    · simp only [get_put,ite_true]
      cases v with
      | integer => exact h.2.2
      | single | double => exact Interactive.Entry.Packed.Number.mantissa h.2

end Binary

end GWBasic.Proofs.Text.Expression
