import GWBasic.Proofs.Text.LineInput.Lookup
import GWBasic.Proofs.Text.Expression.LiteralSource

/-! Relate the LINE INPUT action to its three parsing decisions. A valid prompt must be followed by a semicolon. An omitted prompt starts the same target lookup immediately. -/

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


def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.linePrompt w (args xs))
    fun e st v => .pure (.next (context e st v.1 v.2.1 v.2.2.1 ⟨loc,rest xs,lines⟩ v.2.2.2 ⟨.editing,[]⟩))

def clause (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  let check := fun msg raw => perform .terminal (env.state w pending) loc env (Spec.Expression.target w raw)
    (Assignment.resolveTarget w loc (request loc lines msg) (rest xs))
  match args xs with
  | .char '"' :: chars =>
    let prompt := chars.takeWhile (· != quote)
    match spaces (chars.drop (prompt.length+1)) with
    | .char ';' :: more => check (Spec.expand prompt) (spaces more)
    | _ => lift env (Spec.report .terminal (env.state w pending) loc .syntaxError)
  | raw => check "" raw

theorem clauseEq (tokens : Tokens xs) :
    run w env pending loc lines (.keyword .input :: xs) =
      clause w env pending loc lines (spaces xs) := by
  have a : args (.keyword .input :: xs) = .keyword .input :: args xs := rfl
  have b : rest (.keyword .input :: xs) = rest xs := rfl
  rw [run,clause,a,b,trimmed tokens,sameRest tokens,Spec.Session.linePrompt]
  dsimp only
  generalize spaces (args xs) = raw
  split
  case' h_1 =>
    simp only [quote]
    split
    case' h_1 => rename_i eq;rw [eq]
    case h_2 =>
      rename_i miss
      split
      · exact False.elim (miss _ (by assumption))
      · rfl
  all_goals simp only [Action.bind,Action.pure]
  all_goals
    congr 1
    funext e st target
    obtain ⟨sym,ix,ys⟩ := target
    cases lookup : (sym.scalar ix).isNone <;>
      simp only [Assignment.resolveTarget,Assignment.ignoreCell,lookup,Bool.false_eq_true,ite_true,ite_false,
        Action.bind,Action.pure,request,Spec.Action.expect]
    case' true =>
      congr 1
      funext d u pair
    all_goals
      cases sym.kind <;> simp only [Option.isNone_none,Option.isNone_some,ite_true,
        Bool.false_eq_true,ite_false,Action.pure,Action.write] <;> rfl

theorem plain (no : ¬∃ ts, args xs = quote :: ts) :
    clause w env pending loc lines xs = resolve w env pending loc lines "" xs := by
  rw [clause]
  split
  · exact False.elim (no ⟨_,by assumption⟩)
  · rfl

def suffix (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (prompt : String) (xs : Code) :=
  match args xs with
  | .char ';' :: more => perform .terminal (env.state w pending) loc env (Spec.Expression.target w (spaces more))
      (Assignment.resolveTarget w loc (request loc lines prompt) (rest xs))
  | _ => lift env (Spec.report .terminal (env.state w pending) loc .syntaxError)

theorem quoted (span : Span cs closed ys) (valid : Tokens ys) :
    clause w env pending loc lines (quote :: Expression.Literal.text cs closed ys) =
      suffix w env pending loc lines (String.ofList cs) (spaces ys) := by
  have a : args (quote :: Expression.Literal.text cs closed ys) = quote :: Expression.Literal.text cs closed (args ys) :=
    congrArg Prod.fst span.split
  have b : rest (quote :: Expression.Literal.text cs closed ys) = rest ys := by rw [rest,span.split]
  obtain ⟨first,last⟩ := Expression.Literal.fields span
  rw [clause,suffix,a,b,trimmed valid,sameRest valid]
  simp only [first,List.length_map,last,Expression.Literal.raw]
  split
  · rename_i eq;rw [eq];rfl
  · rename_i miss
    split
    · exact False.elim (miss _ (by assumption))
    · rfl

end GWBasic.Proofs.Text.LineInput
