import GWBasic.Proofs.Text.Loop.Fields
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Evaluation.Check

/-! Expose the continuations of Session.bounds. These are the three expression calls and their error and conversion order. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Kept origin updateOrigin siteBounds)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow.Stack.Extended (pushSize saveCursor)
open Statement (Rest)
variable {v : Value} {j : Nat} {bs : List UInt8}
open Entry.Flow.Loop (storeRegs narrowBytes)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended (region)
variable {start bound stride : Value}
open Evaluation (Focus)
open Expression (args rest Success budget Consumed Returned)
open Spec (Datum Variable)
open Spec.Session (perform invalidCounter Transition)
variable {raw tail after : Code} {depth need : Nat} {d : Datum}


def numberAt (loc : Option Nat) (kind : NumericType) (k : Action.Done Value)
    (env : Spec.Environment) (st : Spec.State) (d : Datum) :=
  perform .terminal st loc env d.number fun e s v =>
    perform .terminal s loc e (Spec.Action.liftEval (v.coerceTo kind)) k

def afterStep (p : Spec.Cursor) (var : Variable) (start bound : Value) (after : Code) : Action.Done Value :=
  fun e st stride =>
    if after = [] then lift e (Spec.enterLoop .terminal st p ⟨var,start,bound,stride⟩ invalidCounter)
    else lift e (Spec.report .terminal st p.line .syntaxError)

def stepValue (p : Spec.Cursor) (var : Variable) (start bound : Value) : Success :=
  fun e st pair => numberAt p.line var.kind (afterStep p var start bound pair.2) e st pair.1

def afterLimit (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable)
    (depth : Nat) (start : Value) (after : Code) : Action.Done Value :=
  fun e st bound =>
    if depth < Spec.frameLimit then
      match after with
      | [] => stepValue p var start bound e st (.int 1,[])
      | .keyword .stride :: step =>
        perform .terminal st p.line e (Spec.Expression.read w step) (stepValue p var start bound)
      | _ => lift e (Spec.report .terminal st p.line .syntaxError)
    else lift e (Spec.report .terminal st p.line .memory)

def limitValue (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable) (depth : Nat) (start : Value) : Success :=
  fun e st pair => numberAt p.line var.kind (afterLimit w p var depth start pair.2) e st pair.1

def afterStart (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable) (depth : Nat)
    (after : Code) : Action.Done Value :=
  fun e st start =>
    match after with
    | .keyword .to :: more =>
      perform .terminal st p.line e (Spec.Expression.read w more) (limitValue w p var depth start)
    | _ => lift e (Spec.report .terminal st p.line .syntaxError)

def startValue (w : Spec.Workspace) (p : Spec.Cursor) (var : Variable) (depth : Nat) : Success :=
  fun e st pair =>
    if var.kind = .double then lift e (Spec.report .terminal st p.line .typeMismatch)
    else numberAt p.line var.kind (afterStart w p var depth pair.2) e st pair.1

def header (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending) (p : Spec.Cursor) (xs : Code) :=
  perform .terminal (env.state w pending) p.line env (Spec.Session.bounds (env.state w pending) xs)
    (fun e st h => lift e (Spec.enterLoop .terminal st p h invalidCounter))

theorem headerEq (var : Variable) (eq : Spec.variable? xs = some (var,.char '='::raw)) :
    header env w pending p xs = perform .terminal (env.state w pending) p.line env
      (Spec.Expression.read w raw) (startValue w p var env.stack.length) := by
  rw [header,Spec.Session.bounds,eq]
  split
  case h_2 => rename_i no;exact (no _ _ rfl).elim
  rename_i nm rhs matchEq
  cases matchEq
  rw [Action.bind]
  congr 1
  funext e st pair
  obtain ⟨d,tail⟩ := pair
  dsimp only [startValue,numberAt]
  rw [Action.bind,Spec.Action.expect]
  by_cases double : var.kind = .double
  · rw [ite_eq_left double,double];rfl
  rw [ite_eq_right double]
  simp only [bne_iff_ne,ne_eq,double,not_false_eq_true,ite_true,Action.bind,Action.pure]

  congr 1
  funext e st x
  congr 1
  funext e st initial
  dsimp only [afterStart]
  split
  case h_2 =>
    rename_i no
    split
    · exact (no _ rfl).elim
    · rfl
  rw [Action.bind]
  congr 1
  funext e st value
  obtain ⟨limit,tokens⟩ := value
  simp only [Action.bind,limitValue,numberAt]
  congr 1
  funext e st x
  congr 1
  funext e st limit
  simp only [afterLimit,Spec.Action.expect,decide_eq_true_eq]
  by_cases space : env.stack.length < Spec.frameLimit
  · simp only [space,ite_true,Action.pure]
    split
    · simp only [Action.bind,Action.pure,stepValue,numberAt]
      rfl
    · rw [Action.bind]
      congr 1
      funext e st pair
      obtain ⟨d,more⟩ := pair
      simp only [Action.bind,stepValue,numberAt]
      congr 1
      funext e st x
      congr 1
      funext e st stride
      cases more <;> rfl
    · rename_i empty no
      split
      · exact (empty rfl).elim
      · exact (no _ rfl).elim
      · rfl
  simp only [space,ite_false]
  rfl

end GWBasic.Proofs.Text.Loop
