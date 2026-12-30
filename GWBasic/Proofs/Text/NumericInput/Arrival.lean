import GWBasic.Proofs.Text.NumericInput.Checkpoint

/-! A numeric prompt suspends the real command. Each possible submission restarts with a saved request, its cursor and its target list. -/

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

abbrev state (env : Runtime) (w : Spec.Workspace) (req : Request) : Spec.State :=
  env.reset.state w (.answer req)

def context (env : Runtime) (w : Spec.Workspace) (req : Request)
    (e : Spec.Keyboard.State) : Spec.Session.Context :=
  {env,state := .answer e (state env w req) req}

inductive Arrival : Invariant where
  | answer {w env shadow r last req xs ys s m y line u : _}
      (h : Active w env shadow req.resume.line req.resume.following textpc%L.waitForInput_12 s m)
      (request : RequestAt w shadow r last req xs ys s)
      (park : Parked s m 1 y) (ok : LineOK line) (sent : Transferred y line u) :
      Arrival (context env w req ⟨.ready,line⟩) none u

def Includes (P : Invariant) := ∀ {s c m}, Arrival s c m → P s c m

theorem wait (inc : Includes P)
    (h : Active w env shadow req.resume.line req.resume.following textpc%L.waitForInput s m)
    (request : RequestAt w shadow r last req xs ys s) (enough : 7 ≤ gas) :
    Matches (Related P) (.pure (.next (context env w req ⟨.editing,[]⟩)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 7
  obtain ⟨t,u,fr,a,_,y,park,eq⟩ := Answer.numericWait h k
  rw [eq]
  exact .next (.editing (w:=.answer (state env w req) req) (ctx:=context env w req ⟨.editing,[]⟩)
    LineOK.empty Reader.empty_editor (park.nonzero (by decide))
    (fun _ _ ok sent => inc (.answer a (request.same fr.mem) park ok sent)))

theorem ask (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending) (req : Request) :
    lift env (Spec.ask (env.state w pending) req) =
      output (encoded req.prompt) (.pure (.next (context env w req ⟨.editing,[]⟩))) := by
  rw [lift,Spec.ask,Spec.emit,Entry.map_output]
  rfl

def response (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  lift env (match parsed loc lines xs with
    | none => Spec.report .terminal (env.state w pending) loc .syntaxError
    | some request => Spec.ask (env.state w pending) request)

/-- A retry and an original INPUT command enter the very same handler. -/
def Enter (P : Invariant) : Prop :=
  ∀ {w env shadow r loc lines last xs s m gas}, CodeOK r.encoded.body →
    Statement.normalized r = .keyword .input :: xs →
    SourceAt w shadow r s loc lines last →
    Active w env shadow loc lines textpc%L.inputCmd s m →
    Cursor last (packed (.keyword .input :: xs)) s → 4000000 ≤ gas →
    ∀ pending, Matches (Related P) (response env w pending loc lines xs)
      (Console.cycle .terminal gas (.running none m))

end GWBasic.Proofs.Text.NumericInput
