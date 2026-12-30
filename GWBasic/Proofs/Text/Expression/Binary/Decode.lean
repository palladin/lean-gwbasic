import GWBasic.Proofs.Text.Expression.Binary.Comparisons
import GWBasic.Proofs.Text.Expression.Binary.Logical

/-! The physical operator test coincides with the source parser
on every non-delimiter byte in an aligned expression. -/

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


theorem compressed (h : Input r xs) (active : head xs = 243 ∨ head xs = 238 ∨ head xs = 239) :
    Decoded r xs := by
  cases xs with
  | nil => rcases active with e|e|e <;> contradiction
  | cons t xs =>
    rw [head_cons] at active
    cases t with
    | keyword v =>
      cases v <;> first | exact modulo h | rcases active with e|e|e <;> contradiction
    | char c =>
      have same := Interactive.Entry.Store.Extended.printable_byte (h.ok c (by simp))
      change c.toNat.toUInt8 = 243 ∨ c.toNat.toUInt8 = 238 ∨ c.toNat.toUInt8 = 239 at active
      rcases active with e|e|e
      · have known := h.known c (by simp)
        rw [e] at known
        rcases known with small|mark
        · rw [←same,e] at small;contradiction
        · contradiction
      · have eq : c = Char.ofNat 238 := by rw [←Statement.char_code h.ok,e];rfl
        subst c;exact andBits h
      · have eq : c = Char.ofNat 239 := by rw [←Statement.char_code h.ok,e];rfl
        subst c;exact orBits h
    | numeric v => cases v <;> simp [tag,tokenBytes,Spec.Value.kind] at active
    | _ => rcases active with e|e|e <;> contradiction

theorem decode (h : Input r xs) (active : priority (head xs) ≠ 39) : Decoded r xs := by
  have select : ∀ b : UInt8, priority b ≠ 39 →
      b = 94 ∨ b = 42 ∨ b = 47 ∨ b = 92 ∨ b = 43 ∨ b = 45 ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨
      b = 243 ∨ b = 238 ∨ b = 239 := by decide +kernel
  rcases select _ active with e|e|e|e|e|e|e|e|e|e
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '^' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .power
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '*' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .times
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '/' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .divide
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '\\' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .quotient
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '+' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .plus
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '-' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact simple h .minus
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '<' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact lt h
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '=' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact eq h
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '>' :: ys := Control.Path.symbol h.toTail.toTokens e
    exact gt h
  · exact compressed h e

end Binary

end GWBasic.Proofs.Text.Expression
