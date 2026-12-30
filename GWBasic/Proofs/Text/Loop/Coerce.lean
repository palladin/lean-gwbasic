import GWBasic.Proofs.Text.Loop.Header
import GWBasic.Proofs.Text.Loop.LimitSite
import GWBasic.Proofs.Text.Loop.StepSite
import GWBasic.Proofs.Text.Expression.Scanned

/-! Use the same conversion proof for the start, limit, and step. A warning resets the terminal column and continues with the saturated value. -/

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
open Entry.Scan.Extended.Conversion (Site deliveryRegs callRegs)
variable {k : Action.Done Value} {next : Int64}


def Converted (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (stop n : Nat) (xs : Code) (dst : Int64)
    (env : Runtime) (s : CPU.State) (kind : NumericType) (pending : Spec.Pending)
    (k : Action.Done Value) (need : Nat) : Prop :=
  ∀ {e t u v gas}, Focus w e shadow r loc lines stop n xs dst t u → e.stack = env.stack →
    t.mem = s.mem → t.get .X2 = s.get .X2 → Holds t v → v.kind = kind → need ≤ gas →
    Matches (Related P) (k e (e.state w pending) v) (Console.cycle .terminal gas (.running none u))

theorem coerce (site : Site pc dst) (h : Focus w env shadow r loc lines stop n xs pc s m)
    (held : Holds s v) (target : s.get .X8 = width kind)
    (pending : Spec.Pending) (k : Action.Done Value)
    (enough : need+403 ≤ gas) (base : 2000000 ≤ need)
    (cont : Converted P w shadow r loc lines stop n xs dst env s kind pending k need)
    (final : region.cut dst = true := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.liftEval (v.coerceTo kind)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 403
  obtain ⟨l,t,lo,out⟩ := site.run held target g
  generalize cv : v.coerceTo kind = result at out ⊢
  cases out with
  | @ok z fr val path =>
    obtain ⟨u,last,kept,eq⟩ := Expression.scanned h.machine path final
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some z by rw [cv];rfl)
    rw [eq]
    exact cont (h.move fr last kept) rfl fr.mem (fr.reg _ (by decide)) val typed (by omega)
  | error fr path =>
    obtain ⟨u,last,kept,eq⟩ := Expression.scanned h.machine path
    rw [eq]
    exact (h.move fr last kept).active.fail Control.Repair.correction .overflow pending (by omega)
  | @warning z fr column val path =>
    unfold Spec.emit Entry.Scan.Extended.exec at path
    rw [Block.exit final l t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) h.machine.rep path
    have last : Expression.Temps.At n dst t u := ⟨rep,h.machine.area.upper kept⟩
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some z by rw [cv];rfl)
    rw [same,Spec.Action.liftEval,Action.bind,Action.write]
    exact Entry.output_match _ (cont (h.update fr last kept 0 (Nat.zero_le _) column)
      rfl fr.mem (fr.reg _ (by decide)) val typed (by omega))

end GWBasic.Proofs.Text.Loop
