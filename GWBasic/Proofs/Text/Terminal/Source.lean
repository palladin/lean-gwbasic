import GWBasic.Proofs.Text.Terminal.Loop
import GWBasic.Proofs.Text.Screen.KeySpec

/-! Recover each of the four statement names dispatched to screenCommand. Identifier boundaries and the statement splitter agree even when the arguments are malformed. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Spec.Text (colorCode)
open Evaluation (resume)
variable {raw tail : Code} {k : Action.Done Args} {steps : List Nat}
open Expression.Temps (At Kept skipCost)
variable {cs : List Case} {idx : Nat}
open Expression (Consumed Growth trimmed)
open Statement (normalized handler body Command Handler route spelling)
open Interactive.Entry.Flow (Shape split_spaces space_free)
open Screen (mark Aligned)
open Record (unpack)


def Setting.marker (key : Setting) := mark key.tag.toUInt8

private theorem names : ∀ b : UInt8, (if b = 0 ∨ b = 39 then Handler.endLine else route b) = .screen →
    b = 153 ∨ b = 154 ∨ b = 155 ∨ b = 156 := by decide +kernel

theorem start (ok : CodeOK r.encoded.body) (eq : handler (body r) = .screen) :
    ∃ key : Setting, ∃ xs, normalized r = key.marker :: xs ∧ Tail r xs ∧ Aligned xs := by
  have tokens := Tail.start ok
  rw [Statement.physical ok] at eq
  cases first : normalized r with
  | nil => rw [first] at eq;contradiction
  | cons t xs =>
    rw [first] at tokens eq
    simp only [handler,Statement.first_token] at eq
    have name : ∃ key : Setting, t = key.marker := by
      cases t with
      | keyword kw => cases kw <;> contradiction
      | char d =>
        have code := Statement.char_code tokens.ok
        rcases names d.toNat.toUInt8 eq with h|h|h|h <;> rw [h] at code <;> rw [←code]
        · exact ⟨.screen,rfl⟩
        · exact ⟨.color,rfl⟩
        · exact ⟨.width,rfl⟩
        · exact ⟨.locate,rfl⟩
      | numeric v => cases v <;> contradiction
      | _ => contradiction
    obtain ⟨key,rfl⟩ := name
    refine ⟨key,xs,rfl,tokens.drop ?_,Screen.afterMarker first (by cases key <;> decide)⟩
    have shape : Shape .code (spelling key.name ++ unpack xs) := by cases key <;> exact tokens.shape
    cases key with
    | screen | locate =>
      change Shape .code (_ :: _ :: _ :: _ :: _ :: _ :: unpack xs) at shape
      exact shape.step.step.step.step.step.step
    | color | width =>
      change Shape .code (_ :: _ :: _ :: _ :: _ :: unpack xs) at shape
      exact shape.step.step.step.step.step

theorem spec (cmd : Command w env) (start : normalized cmd.row = key.marker :: xs)
    (a : Tokens xs) : cmd.spec = control key w env cmd.pending cmd.loc cmd.following (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  have spelling' : unpack (key.marker :: xs) = spelling key.name ++ unpack xs := by cases key <;> rfl
  rw [spelling'] at parsed
  have name := Statement.spelled (ds:=key.name.toList) (by cases key <;> decide)
    (Statement.identifier_edge start (by cases key <;> decide)).split
  have read : Spec.identifier (spelling key.name ++ (splitArgs (unpack xs)).1) =
      (key.name,(splitArgs (unpack xs)).1) := by simpa [spelling,splitArgs] using name
  have split : Spec.Parser.splitStatement (spelling key.name ++ unpack xs) =
      (spelling key.name ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := by cases key <;> rfl
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed,split,control,args,rest,←a.source,split_spaces]
  dsimp only
  cases key <;> simp only [Setting.name,spelling] at read ⊢ <;> simp only [read] <;> rfl

end GWBasic.Proofs.Text.Terminal
