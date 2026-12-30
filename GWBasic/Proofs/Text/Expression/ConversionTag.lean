import GWBasic.Proofs.Text.Expression.OpenGroup

/-! Decode the three conversion keywords from their actual bytes
and identify the opening parenthesis in the source expression. -/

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

namespace Convert
open Spec (NumericType Value Keyword)
open Interactive.Entry.Packed (width)
variable {kind : NumericType} {zs : Code}

def name : NumericType → Keyword
  | .integer => .cint
  | .single => .csng
  | .double => .cdbl

theorem decoded (valid : Tokens xs) (test : Unary.conversion (head xs) = some kind) :
    ∃ ys, xs = .keyword (name kind) :: ys := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    refine ⟨xs,?_⟩
    cases t with
    | keyword v => cases v <;> first | contradiction | rw [←Option.some.inj test];rfl
    | char c =>
      have no : ∀ b : UInt8, (b.toNat ≤ 126 ∨ Statement.marker b) →
          Unary.conversion b = none := by decide +kernel
      have same := Interactive.Entry.Store.Extended.printable_byte (valid.ok c (by simp))
      have bad := no c.toNat.toUInt8 ((valid.known c (by simp)).imp_left (by rw [same];exact id))
      cases bad.symm.trans test
    | numeric v => cases v <;> contradiction
    | _ => contradiction

theorem source (h : Input r (.keyword (name kind) :: xs)) :
    Input r (spaces xs) ∧ Consumed (.keyword (name kind) :: xs) (spaces xs) ∧
      args (.keyword (name kind) :: xs) = .keyword (name kind) :: args xs := by
  have shape : Shape .code (.keyword (name kind) :: unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop (by cases kind <;> exact shape.step)
  have valid := tail.toTokens
  have start : args (.keyword (name kind) :: xs) = .keyword (name kind) :: args xs := by cases kind <;> rfl
  have align : Aligned xs := by
    obtain ⟨k,t,cs,ok,start⟩ := h.aligned
    exact KeywordEnd.following (key := name kind) (by cases kind <;> decide)
      (by cases kind <;> decide) ok [] start.symm
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  refine ⟨⟨tail.spaced,align.spaces,space_free _⟩,⟨?_,?_,?_,(Taken.one start).spaced⟩,start⟩
  · rw [start,List.length_cons,trimmed valid];omega
  · have := valid.length
    change size (spaces xs) < size xs + 1
    omega
  · rw [sameRest valid]
    cases kind <;> rfl

theorem parseAs (w : Spec.Workspace) (fuel : Nat) (kind : NumericType) (valid : Tokens xs) :
    primary w (fuel+1) (.keyword (name kind) :: args xs) =
      match args (spaces xs) with
      | .char '(' :: ts => parse w fuel 0 ts >>= Group.result (some kind)
      | _ => throw (.basic .syntaxError) := by
  rw [trimmed valid]
  cases kind <;> simp only [name] <;> rw [primary]
  all_goals
    generalize spaces (args xs) = ts
    split
    · rfl
    · rename_i no
      split
      · exact False.elim (no _ rfl)
      · rfl

end Convert

end GWBasic.Proofs.Text.Expression
