import GWBasic.Proofs.Text.NumericInput.Checkpoint
import GWBasic.Proofs.Text.Scalar.Call
import GWBasic.Proofs.Interactive.Input.Targets

/-! Relate the parser's target list to repeated scalar reads. Each comma consumes one more target and the final delimiter stays in the source buffer. -/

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

def parse (fuel : Nat) (xs : Code) := Spec.targets.loop fuel (args xs)
def targetPC (fuel : Nat) (xs : Code) : Int64 :=
  if (parse fuel xs).isSome then textpc%L.emitPrompt else textpc%L.syntax

private theorem wrong {cs : Code} {v : Spec.Variable} (read : Spec.variable? (args xs) = some (v,cs))
    (nonempty : cs ≠ []) (no : ∀ tail, cs ≠ .char ',' :: tail) (n : Nat) : parse (n+1) xs = none := by
  rw [parse,Spec.targets.loop,read]
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have ne : c ≠ .char ',' := by intro eq;subst c;exact no cs rfl
    simp

theorem invalid (input : Input r xs) (bad : ¬ alpha (head xs)) (n : Nat) : parse n xs = none := by
  cases n with
  | zero => rfl
  | succ n =>
    cases eq : Spec.variable? (args xs) with
    | none => rw [parse,Spec.targets.loop,eq];rfl
    | some row =>
      obtain ⟨v,cs⟩ := row
      obtain ⟨ne,no⟩ := Scalar.invalid input bad eq
      exact wrong eq ne (no ',' (by simp)) n

theorem single (h : Scalar.Parsed r xs ys i' kind) (done : delimiter (head ys)) (n : Nat) :
    parse (n+1) xs = some [name i' kind] := by
  have empty : args ys = [] := (Control.Path.empty h.tail.toTokens).mpr done
  rw [parse,Spec.targets.loop,h.read,empty];rfl

theorem wrongSeparator (h : Scalar.Parsed r xs ys i' kind) (more : ¬ delimiter (head ys))
    (bad : head ys ≠ 44) (n : Nat) : parse (n+1) xs = none :=
  wrong h.read (mt (Control.Path.empty h.tail.toTokens).mp more)
    (fun ts eq => bad ((h.tail.toTokens.begins 44).mpr ⟨ts,eq⟩)) n

theorem another (h : Scalar.Parsed r xs (.char ',' :: ys) i' kind) (n : Nat) :
    parse (n+1) xs = (parse n (spaces ys)).map (name i' kind :: ·) := by
  rw [parse,Spec.targets.loop,h.read,(h.punct (by decide)).2.2,parse,
    Expression.trimmed h.tail.toTokens.tail]
  cases eq : Spec.targets.loop n (spaces (args ys)) <;> simp [eq]

theorem anotherPC (h : Scalar.Parsed r xs (.char ',' :: ys) i' kind) (n : Nat) :
    targetPC (n+1) xs = targetPC n (spaces ys) := by
  simp [targetPC,another h]

verify_text L.checkTarget .. L.checkTarget_40

private def tests : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.emitPrompt⟩,⟨.eq,58,textpc%L.emitPrompt⟩,⟨.eq,39,textpc%L.emitPrompt⟩,
    ⟨.ne,44,textpc%L.syntax⟩]

open Control.Path (more) in
theorem checks : Entry.Test.Checks Control.Path.exec .X1 textpc%L.checkTarget_36 textpc%L.checkTarget_4 tests := by
  text_chain L.checkTarget_4 to L.checkTarget_36

theorem separatorPC : ∀ b : UInt8, Entry.Test.select textpc%L.checkTarget_36 (CPU.widen b) tests =
    if delimiter b then textpc%L.emitPrompt else
    if b = 44 then textpc%L.checkTarget_36 else textpc%L.syntax := by decide +kernel

end GWBasic.Proofs.Text.NumericInput
