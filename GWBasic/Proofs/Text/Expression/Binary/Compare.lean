import GWBasic.Proofs.Text.Expression.Binary.Pair

/-! A repeated sign starts the next operand. The interpreter consumes
a second sign only when it is different from the first. -/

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


inductive SingleSign : Char → Relation → Prop
  | lt : SingleSign '<' .lt
  | eq : SingleSign '=' .eq
  | gt : SingleSign '>' .gt

theorem comparison {rel : Relation} (h : Input r (.char c::xs)) (sign : SingleSign c rel)
    (stop : ¬joins (.arithmetic (.test rel)) c.toNat.toUInt8 (head (spaces xs))) :
    Decoded r (.char c::xs) := by
  obtain ⟨after,used,start⟩ := h.punct (by cases sign <;> decide)
  refine ⟨.arithmetic (.test rel),args (spaces xs),spaces xs,?_,after,used,after.spaces.symm,
    .first rfl (by cases sign <;> rfl) (.one stop (by cases sign <;> rfl))⟩
  have tokens := after.toTail.toTokens
  rw [start,Incoming.unroll _ (by cases sign <;> intro t <;> simp)]
  have lt : head (spaces xs) = 60 ↔ ∃ ts, args (spaces xs) = .char '<'::ts := tokens.begins 60
  have eq : head (spaces xs) = 61 ↔ ∃ ts, args (spaces xs) = .char '='::ts := tokens.begins 61
  have gt : head (spaces xs) = 62 ↔ ∃ ts, args (spaces xs) = .char '>'::ts := tokens.begins 62
  have rest := trimmed h.toTail.toTokens.tail
  have op : Spec.Parser.operator? 5 (.char c::args xs) = some (.test rel,args (spaces xs)) := by
    unfold Spec.Parser.operator?
    split <;> try contradiction
    case h_8 => rename_i no; exact False.elim (no _ _ rfl rfl)
    rename_i e
    cases e
    dsimp only
    rw [←rest]
    split <;> cases sign <;> first | contradiction | rfl | skip
    all_goals first
      | have yes := lt.mpr ⟨_,by assumption⟩
        exact False.elim (stop ⟨rfl,.inl yes,by rw [yes];decide⟩)
      | have yes := eq.mpr ⟨_,by assumption⟩
        exact False.elim (stop ⟨rfl,.inr (.inl yes),by rw [yes];decide⟩)
      | have yes := gt.mpr ⟨_,by assumption⟩
        exact False.elim (stop ⟨rfl,.inr (.inr yes),by rw [yes];decide⟩)
  rw [Incoming.arithmetic,op]
  cases sign <;> rfl

end Binary

end GWBasic.Proofs.Text.Expression
