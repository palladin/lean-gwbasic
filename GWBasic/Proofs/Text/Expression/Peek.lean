import GWBasic.Proofs.Text.Expression.Pushed
import GWBasic.Proofs.Text.Expression.Finish

/-! Read back the top tag twice. The second load follows the actual
decrement of X6, leaving the preceding operators intact. -/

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

verify_text L.atomReady .. L.atomReady_44
verify_text L.pendingPriority .. L.pendingPriority_12
verify_text L.popOperator .. L.popOperator_20

theorem peekTop (top : s.get .X6 = .ofNat 64 (n+1)) (fit : n < 65536) (lo : 64000 ≤ n)
    (byte : s.read (.ofNat 64 n) = b) (gas : Nat) :
    ∃ t, exec (gas+7) textpc%L.atomReady s = exec gas textpc%L.atomReady_28 t ∧
      Frame s t [.X0,.X27,.X8] ∧ t.get .X8 = CPU.widen b := by
  rw [more (textstep%L.atomReady _),
    more (textstep%L.atomReady_4 _),
    more (textstep%L.atomReady_8 _)]
  have ne : s.get .X6 ≠ 64000#64 := by
    rw [top, ne_eq, ← BitVec.toNat_inj]; simp; omega
  have ge : 64000#64 ≤ s.get .X6 := by
    rw [top, BitVec.le_def, BitVec.toNat_ofNat]; simp; omega
  rw [ite_eq_right (by simp [compared_ge, get_put, ge])]
  rw [more (textstep%L.atomReady_12 _)]
  rw [ite_eq_right (by simp [compared_eq, get_put, ne])]
  rw [more (textstep%L.atomReady_16 _),
    more (textstep%L.atomReady_20 _),
    more (textstep%L.atomReady_24 _)]
  have dec : s.get .X6 - 1 = .ofNat 64 n := by
    rw [top, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  simp only [get_compared, get_put, read_put, read_compared, ite_true, reduceCtorEq,
    ite_false, dec, small_mask fit, byte]
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put]

theorem readOp (top : s.get .X6 = .ofNat 64 (n+1)) (fit : n < 65536) (lo : 64000 ≤ n)
    (byte : s.read (.ofNat 64 n) = b) (gas : Nat) :
    ∃ t, exec (gas+6) textpc%L.popOperator s = exec gas textpc%L.popOperator_24 t ∧
      Frame s t [.X0,.X6,.X27,.X8] ∧ t.get .X6 = .ofNat 64 n ∧ t.get .X8 = CPU.widen b := by
  rw [more (textstep%L.popOperator _),
    more (textstep%L.popOperator_4 _),
    more (textstep%L.popOperator_8 _)]
  have ne : s.get .X6 ≠ 64000#64 := by
    rw [top, ne_eq, ← BitVec.toNat_inj]; simp; omega
  rw [ite_eq_right (by simp [compared_eq, get_put, ne])]
  rw [more (textstep%L.popOperator_12 _),
    more (textstep%L.popOperator_16 _),
    more (textstep%L.popOperator_20 _)]
  have dec : s.get .X6 - 1 = .ofNat 64 n := by
    rw [top, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  simp only [get_compared, get_put, read_put, read_compared, ite_true, reduceCtorEq,
    ite_false, dec, small_mask fit, byte]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put]


end Stack

end GWBasic.Proofs.Text.Expression
