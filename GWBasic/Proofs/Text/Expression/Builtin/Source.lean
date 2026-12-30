import GWBasic.Proofs.Text.Expression.Builtin.Token

/-! Read the keyword at its original source boundary and check the optional dollar suffix before opening the argument list. -/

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

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}


theorem token (h : Input r (f.token :: xs)) :
    Input r (spaces xs) ∧ Consumed (f.token :: xs) (spaces xs) := by
  obtain ⟨k,target,cs,ok,start⟩ := h.aligned
  have large : 126 < (Char.ofNat f.byte.toNat).toNat := by rw [Entry.Reader.char_code];exact f.large
  have aligned := Screen.following (target := target) (k := k) ok [] start.symm large
  have tail : Tail r xs := by
    have shape := h.shape
    apply h.toTail.drop
    cases f
    · exact shape.step.step.step
    · exact shape.step.step.step.step.step.step
    · exact shape.step.step.step
    · exact shape.step.step.step
    · exact shape.step.step.step
    · exact shape.step.step.step
    · exact shape.step.step.step
    · exact shape.step.step.step.step
    · exact shape.step.step.step
  refine ⟨⟨tail.spaced,aligned.spaces,space_free _⟩,consumedChar h.toTail.toTokens ?_ ?_ (by cases f <;> rfl)⟩
  · have eq : args (f.token :: xs) = spelling (Statement.nameOf f.byte) ++ args xs := by cases f <;> rfl
    have pos : 0 < (spelling (Statement.nameOf f.byte)).length := by cases f <;> decide
    erw [eq,List.length_append];omega
  · cases f <;> rfl

def openCall (w : Spec.Workspace) (fuel : Nat) (f : Fn) (xs : Code) : Spec.Action (Datum × Code) := do
  let .char '(' :: tail := xs | throw (.basic .syntaxError)
  return ← Spec.Expression.call w fuel f.name tail

def start (w : Spec.Workspace) (fuel : Nat) (f : Fn) (xs : Code) : Spec.Action (Datum × Code) := do
  if f.dollar then
    let .char '$' :: tail := xs | throw (.basic .syntaxError)
    openCall w fuel f (spaces tail)
  else
    openCall w fuel f xs

theorem source (h : Input r (f.token :: xs)) (fuel : Nat) :
    primary w (fuel+1) (args (f.token :: xs)) = start w fuel f (args (spaces xs)) := by
  have name : Spec.identifier (spelling (Statement.nameOf f.byte) ++ args xs) =
      (Statement.nameOf f.byte,args xs) := by
    have big : 126 < (Char.ofNat f.byte.toNat).toNat := by rw [Entry.Reader.char_code];exact f.large
    have hi := (marker_name h.toTail.toTokens h.aligned big).1
    cases f <;> exact hi
  rw [trimmed h.toTail.toTokens.tail]
  cases f
  case' chr =>
    change Spec.identifier (.char 'C' :: .char 'H' :: .char 'R' :: args xs) = ("CHR",args xs) at name
    change primary w (fuel+1) (.char 'C' :: .char 'H' :: .char 'R' :: args xs) = _
  case' string =>
    change Spec.identifier (.char 'S' :: .char 'T' :: .char 'R' :: .char 'I' :: .char 'N' :: .char 'G' :: args xs) = ("STRING",args xs) at name
    change primary w (fuel+1) (.char 'S' :: .char 'T' :: .char 'R' :: .char 'I' :: .char 'N' :: .char 'G' :: args xs) = _
  case' asc =>
    change Spec.identifier (.char 'A' :: .char 'S' :: .char 'C' :: args xs) = ("ASC",args xs) at name
    change primary w (fuel+1) (.char 'A' :: .char 'S' :: .char 'C' :: args xs) = _
  case' val =>
    change Spec.identifier (.char 'V' :: .char 'A' :: .char 'L' :: args xs) = ("VAL",args xs) at name
    change primary w (fuel+1) (.char 'V' :: .char 'A' :: .char 'L' :: args xs) = _
  case' mid =>
    change Spec.identifier (.char 'M' :: .char 'I' :: .char 'D' :: args xs) = ("MID",args xs) at name
    change primary w (fuel+1) (.char 'M' :: .char 'I' :: .char 'D' :: args xs) = _
  case' str =>
    change Spec.identifier (.char 'S' :: .char 'T' :: .char 'R' :: args xs) = ("STR",args xs) at name
    change primary w (fuel+1) (.char 'S' :: .char 'T' :: .char 'R' :: args xs) = _
  case' int =>
    change Spec.identifier (.char 'I' :: .char 'N' :: .char 'T' :: args xs) = ("INT",args xs) at name
    change primary w (fuel+1) (.char 'I' :: .char 'N' :: .char 'T' :: args xs) = _
  case' peek =>
    change Spec.identifier (.char 'P' :: .char 'E' :: .char 'E' :: .char 'K' :: args xs) = ("PEEK",args xs) at name
    change primary w (fuel+1) (.char 'P' :: .char 'E' :: .char 'E' :: .char 'K' :: args xs) = _
  case' len =>
    change Spec.identifier (.char 'L' :: .char 'E' :: .char 'N' :: args xs) = ("LEN",args xs) at name
    change primary w (fuel+1) (.char 'L' :: .char 'E' :: .char 'N' :: args xs) = _

  all_goals rw [primary]
  all_goals first | (simp only [name];rfl) | simp

end Builtin

end GWBasic.Proofs.Text.Expression
