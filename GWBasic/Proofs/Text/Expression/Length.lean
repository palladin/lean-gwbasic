import GWBasic.Proofs.Text.Expression.Consume
import GWBasic.Proofs.Text.Statement.Limits

/-! The two expression lengths are bounded for every direct or stored
statement suffix. The source length also bounds temporary allocation. -/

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


open Interactive.Entry.Flow (weight_le length_le_weight)
open Interactive.Entry.Reader (chars)

private theorem splitSize (xs : Code) (q : Bool) :
    (Spec.Parser.splitStatement.split false q xs).1.length ≤ xs.length := by
  induction xs generalizing q with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [Spec.Parser.splitStatement.split]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _)

theorem Input.length (h : Input r xs) : (args xs).length ≤ 255 := by
  have suf := h.suffix.trans r.suffix
  have sub : List.IsSuffix (unpack xs) r.origin.source.body := by
    obtain ⟨p,e⟩ := suf
    rw [←Record.row,←e,unpack,unpack,List.flatMap_append]
    exact ⟨_,rfl⟩
  have wt := Interactive.Entry.Flow.Lexical.loop_size r.origin.text.length false
    (chars r.origin.text) Spec.textKeywords
  rw [show (chars r.origin.text).length = r.origin.text.length by simp [chars]] at wt
  exact Nat.le_trans (splitSize _ false) (Nat.le_trans sub.length_le
    (Nat.le_trans (length_le_weight _) (Nat.le_trans wt r.origin.legal.bound)))

theorem Input.bytes (h : Input r xs) : size xs ≤ 1275 := by
  obtain ⟨pre,e⟩ := h.suffix.trans r.suffix
  have l := Statement.code_bound r.origin
  rw [Statement.code,←e,List.flatMap_append,List.length_append] at l
  exact Nat.le_trans (Nat.le_add_left _ _) l

theorem Input.spaces (h : Input r xs) : spaces (args xs) = args xs := by
  rw [←Expression.trimmed h.toTail.toTokens]
  suffices Spec.spaces xs = xs by rw [this]
  cases xs with
  | nil => rfl
  | cons t xs =>
    have ne : t ≠ .char ' ' := fun e => h.trimmed xs (by rw [e])
    simp [Spec.spaces,ne]


end GWBasic.Proofs.Text.Expression
