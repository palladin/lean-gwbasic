import GWBasic.Proofs.Text.LineInput.Clause
import GWBasic.Proofs.Text.Conditional.Choose

/-! The LINE marker requires the genuine INPUT token before either an optional prompt or a target. -/

namespace GWBasic.Proofs.Text.LineInput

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
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)
open Expression (Caller)
open Evaluation (focus)
open Statement (normalized handler body Command)
open Record (unpack)
variable {raw tail zs : Code}
open Expression.Literal (quote Span charBytes)
open Expression (trimmed sameRest)
open Expression.Temps (skipCost)
open Evaluation (bound skipBound skipNext)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (PointerAt)
open Expression.Literal (ending)
open Interactive.Entry.Store (printable_byte)
open Control.Path (nextRegs)


verify_text L.lineCommand .. L.lineCommand_12

private theorem needInput (tokens : Tokens xs) (eq : args xs = .keyword .input :: ys) : head xs = 133 := by
  apply (tokens.symbol 133).mp
  rw [args,splitArgs] at eq
  cases h : unpack xs with
  | nil => rw [h] at eq;exact nomatch eq
  | cons t ts =>
    rw [h,Spec.Parser.splitStatement.split] at eq
    split at eq
    · exact nomatch eq
    split at eq
    · exact nomatch eq
    obtain rfl := (List.cons.inj eq).1
    rfl

theorem inputKeyword (inc : Includes P) (h : Focus w env shadow r loc lines last 0 xs textpc%L.lineCommand_4 s m)
    (enough : 131540000 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,_,hb,eb⟩ := h.require 133 textpc%L.lineCommand_12 (textstep%L.lineCommand_4 _)
    (fun s => textstep%L.lineCommand_8 s) g
  rw [eb]
  have tokens := h.input.toTail.toTokens
  by_cases test : head xs = 133
  · rw [ite_eq_left test] at hb
    obtain ⟨ts,rfl⟩ := (Conditional.leadingKey (key:=.input) tokens).mp test
    have input := Conditional.afterKey h.input.suffix tokens
    have := skipNext h.input.toTail
    obtain ⟨k,rfl⟩ := splitGas g (skipCost ts)
    obtain ⟨t,u,last',eu⟩ := Focus.beginArgs h.ok input tokens.tail hb.source hb.active
      (b:=133) hb.cursor hb.counter (dst:=textpc%L.lineCommand_16) (textstep%L.lineCommand_12 _) k
    rw [clauseEq tokens.tail,eu]
    exact readClause inc last' (by omega)
  · rw [ite_eq_right test] at hb
    rw [run,Spec.Session.linePrompt]
    · exact hb.active.fail Control.Repair.correction .syntaxError pending (by omega)
    · exact fun _ eq => test (needInput tokens eq)

end GWBasic.Proofs.Text.LineInput
