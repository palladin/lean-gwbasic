import GWBasic.Proofs.Text.Expression.Binary.Decode

/-! The machine compares priority bytes in the opposite order to the
parser's precedence levels. Both reserve a place for unary signs. -/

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

open Stack (regs)
variable {ch top : UInt8}


theorem ordered {i j : Nat} (a : 31 ≤ i ∧ i < 39) (b : 31 ≤ j ∧ j < 39) :
    precedence i < precedence j ↔ j < i := by
  unfold precedence
  split <;> split <;> omega

theorem widen_nat (b : UInt8) : (CPU.widen b).toNat = b.toNat := by simp [CPU.widen]

theorem present (h : priority ch = CPU.widen (level op)) : priority ch ≠ 39 := by
  have lt := range op
  rw [h,ne_eq,←BitVec.toNat_inj,widen_nat]
  change (level op).toNat ≠ 39;omega

theorem above (h : priority ch = CPU.widen (level op)) (le : 8 ≤ rank op) :
    ch = 94 := by
  have := range op
  have eq : level op = 31 := by
    unfold rank precedence at le
    rw [←UInt8.toNat_inj]
    change (level op).toNat = 31
    split at le <;> omega
  rw [eq] at h
  exact (by decide +kernel : ∀ c : UInt8, priority c = CPU.widen 31 → c = 94) ch h

theorem stronger (h : priority ch = CPU.widen (level op))
    (tag : 31 ≤ top.toNat ∧ top.toNat < 39) (le : precedence top.toNat + 1 ≤ rank op) :
    Incoming.next ch (CPU.widen top) = textpc%L.priority_8 := by
  have lt := (ordered tag (range op)).mp le
  have no : ¬CPU.widen top ≤ priority ch := by
    rw [h,BitVec.le_def,widen_nat,widen_nat]
    omega
  rw [Incoming.next,ite_eq_right (present h),ite_eq_right no]

theorem weaker {ch : UInt8} (tag : 31 ≤ top.toNat ∧ top.toNat < 39)
    (endPos : priority ch = 39 ∨ precedence (priority ch).toNat < precedence top.toNat + 1) :
    Incoming.next ch (CPU.widen top) = textpc%L.sumReduce := by
  have lo : ¬39 ≤ CPU.widen top := by
    rw [BitVec.le_def,widen_nat]
    exact Nat.not_le.mpr tag.2
  rw [Incoming.next]
  by_cases idle : priority ch = 39
  · rw [ite_eq_left idle,ite_eq_right lo]
  have entry : ∀ c : UInt8, priority c ≠ 39 → 31 ≤ (priority c).toNat ∧ (priority c).toNat < 39 :=
    by decide +kernel
  have enough : CPU.widen top ≤ priority ch := by
    rw [BitVec.le_def,widen_nat]
    have := ordered tag (entry ch idle)
    have := endPos.resolve_left idle
    omega
  rw [ite_eq_right idle,ite_eq_left enough]

end Binary

end GWBasic.Proofs.Text.Expression
