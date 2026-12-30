import GWBasic.Proofs.Text.NumericInput.Prompt
import GWBasic.Proofs.Interactive.Input.Parse
import GWBasic.Proofs.Text.LineInput.Closing

/-! The prompt parser accepts a semicolon or comma after a closed string. A missing quote or separator fails before the program can ask for an answer. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}
open Entry.Flow (packed size head splitArgs)
open Entry.Flow.Stack (savedBytes word)
open Entry.Flow renaming address → positionOf
open Control (SourceAt Tokens Tail)
open Spec (Code Token spaces Request)
open Statement (Fragment Cursor)
open Expression (Input args rest)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Entry (encoded output_match)
variable {xs ys zs : Code} {req : Request} {r : Fragment} {loc : Option Nat}
  {lines : List Spec.Line} {last : Nat} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow.Assignment (name)
open Entry.Flow (space_free)
open Entry (leading)
open Defaults (alpha)
open Statement (delimiter)
variable {i' : Fin 26} {kind : Spec.NumericType} {prompt : String}
open Entry.Flow.Input (Prompt)
open Expression.Literal (quote Span charBytes ending)
open Expression (trimmed sameRest PointerAt)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}

def clause (loc : Option Nat) (lines : List Spec.Line) (ys : Code) :=
  Spec.inputRequest (args ys) ⟨loc,rest ys,lines⟩

theorem plain (no : ¬begins quote (args ys)) :
    clause loc lines ys = request "? " loc lines ys := by
  rw [clause,Spec.inputRequest]
  · simp [request]
    cases Spec.targets (args ys) <;> rfl
  · exact fun tail e => no ⟨tail,e⟩

def separator (msg : String) (loc : Option Nat) (lines : List Spec.Line) (ys : Code) :=
  let make := fun text tail => (Spec.targets (spaces tail)).map fun names =>
    Request.mk text names ⟨loc,rest ys,lines⟩
  match args ys with
  | .char ';' :: tail => make (msg ++ "? ") tail
  | .char ',' :: tail => make msg tail
  | _ => none

theorem quoted (span : Span cs closed ys) (valid : Tokens ys) :
    clause loc lines (quote :: Expression.Literal.text cs closed ys) =
      if closed then separator (String.ofList cs) loc lines (spaces ys) else none := by
  have a : args (quote :: Expression.Literal.text cs closed ys) =
      quote :: Expression.Literal.text cs closed (args ys) := congrArg Prod.fst span.split
  have b : rest (quote :: Expression.Literal.text cs closed ys) = rest ys := by rw [rest,span.split]
  have drop : (Expression.Literal.text cs closed (args ys)).drop cs.length = ending closed (args ys) := by
    unfold Expression.Literal.text
    simp
  have first := (Expression.Literal.fields span).1
  rw [clause,a,b,Spec.inputRequest]
  simp only [first,List.length_map,drop,Expression.Literal.raw]
  cases closed with
  | false => rw [span.final rfl];rfl
  | true =>
    rw [ite_eq_left (by rfl),separator,trimmed valid,sameRest valid]
    simp [ending,quote]
    split
    · rename_i tail eq;rw [eq];cases e : Spec.targets (spaces tail) <;> simp [e]
    · rename_i tail eq;rw [eq];cases e : Spec.targets (spaces tail) <;> simp [e]
    · rename_i a b
      split
      · exact False.elim (a _ (by assumption))
      · exact False.elim (b _ (by assumption))
      · rfl

def marker (question : Bool) : UInt8 := if question then 59 else 44
def message (prompt : String) (question : Bool) := if question then prompt ++ "? " else prompt

theorem afterMark (q : Bool) (input : Input r (.char (Char.ofNat (marker q).toNat) :: ys)) :
    Input r (spaces ys) ∧ separator prompt loc lines (.char (Char.ofNat (marker q).toNat) :: ys) =
      request (message prompt q) loc lines (spaces ys) := by
  obtain ⟨after',used,e⟩ := input.punct (by cases q <;> decide)
  refine ⟨after',?_⟩
  rw [separator,e,request,trimmed input.toTail.toTokens.tail,used.next]
  cases q <;> rfl

end GWBasic.Proofs.Text.NumericInput
