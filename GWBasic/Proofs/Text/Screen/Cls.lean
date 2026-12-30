import GWBasic.Proofs.Text.Screen.Clear
import GWBasic.Proofs.Text.Expression.Boundary
import GWBasic.Proofs.Text.Control.Invalid

/-! Synchronize the CLS dispatcher. Only an explicit mode requires
evaluation of a typed BASIC expression. -/

namespace GWBasic.Proofs.Text.Screen.Cls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

def evaluate (cmd : Command w env) (args rest : Code) :=
  Spec.Session.perform .terminal (env.state w cmd.pending) cmd.loc env
    (Spec.Text.cls w (spaces args))
    (fun e st _ => Spec.Session.lift e (Spec.advance .terminal st ⟨cmd.loc,rest,cmd.following⟩))

theorem specification (cmd : Command w env) (start : normalized cmd.row = .keyword .cls :: xs) :
    cmd.spec = evaluate cmd (splitArgs (unpack xs)).1 (splitArgs (unpack xs)).2 := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .cls :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  rfl

theorem plain (cmd : Command w env) (a : Tokens xs) (done : delimiter (head (spaces xs))) :
    evaluate cmd (splitArgs (unpack xs)).1 (splitArgs (unpack xs)).2 =
      cleared env.keyBar (Spec.Session.lift env
        (Spec.advance .terminal (env.reset.state w cmd.pending)
          ⟨cmd.loc,(splitArgs (unpack (spaces xs))).2,cmd.following⟩)) := by
  have empty := (Control.Path.empty a.rest).mpr done
  rw [←a.source,split_spaces] at empty ⊢
  dsimp only at empty ⊢
  rw [evaluate,empty]
  rcases env with ⟨⟨_,_,_,_,_,bar⟩,_,_,_⟩
  cases bar <;> rfl

def Value (P : Invariant) : Prop :=
  ∀ {w env shadow s m last xs gas} (cmd : Command w env),
    normalized cmd.row = .keyword .cls :: xs → ¬delimiter (head (spaces xs)) →
    SourceAt w shadow cmd.row s cmd.loc cmd.following last →
    Active w env shadow cmd.loc cmd.following textpc%L.clsArgument_24 s m →
    Cursor last (packed (spaces xs)) s → Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes →
    131500000 ≤ gas →
    Matches (Related P) (evaluate cmd (splitArgs (unpack xs)).1 (splitArgs (unpack xs)).2)
      (Console.cycle .terminal gas (.running none m))

theorem correct (value : Value P) (cmd : Command w env) (start : handler (body cmd.row) = .cls)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.cls s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens⟩ := Control.starts (k := .cls) cmd.ok start
  rw [specification cmd first]
  rw [Statement.physical cmd.ok,first] at cur
  change Cursor last (keywordByte .cls :: packed xs) s at cur
  obtain ⟨g,t,u,ge,fr,last,atArg,upper,same⟩ :=
    Control.inspect drop check target cut (by decide) a tokens cur enough
  rw [same]
  unfold branch at atArg
  split at atArg
  · rename_i done
    have h := Tail.start cmd.ok
    rw [first] at h
    have shape : Shape .code (.keyword .cls :: unpack xs) := h.shape
    rw [plain cmd tokens done]
    exact display cmd.ok (h.drop shape.step).spaced (Expression.afterKeyword first).spaces done (src.keep fr) atArg last cmd.pending (by omega)
  · rename_i arg
    exact value cmd first arg (src.keep fr) atArg last
      ((upper.memory _ _ (by decide) (by decide)).trans scratch) ge

theorem direct (value : Value P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .cls) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact correct value cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem stored (value : Value P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .cls) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact correct value cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text.Screen.Cls
