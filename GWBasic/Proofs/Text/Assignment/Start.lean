import GWBasic.Proofs.Text.Assignment.Lookup

/-! Explicit and implicit assignments share the same target lookup and right-hand side. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}


verify_text L.let .. L.assign
verify_text L.storeNamed .. L.storeNamed_4

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.assignment w (args xs))
    (continueAt loc lines (rest xs))

theorem assign (h : Focus w env shadow r loc lines last 0 xs textpc%L.assign s m)
    (enough : budget {} xs+4 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.assign _) (j+3)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.storeNamed _) (j+2)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.storeNamed_4 _) (j+1)
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.named _) j
  let t := ((s.put .X6 64000).put .X30 textpc%L.storeNamed_8).put .X3 0
  have fr : Frame s t [.X6,.X30,.X3] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have top := (h.move fr hd (ka.trans (kb.trans (kc.trans kd)))).top (by simp [t,get_put])
  rw [run,source,ea,eb,ec,ed]
  exact Evaluation.lookup top (by simp [t,get_put,flag])
    (by simp [t,CPU.returnPC,get_put];rfl) (by omega) afterName

theorem explicitSpec (cmd : Command w env) (start : normalized cmd.row = .keyword .letVar :: xs)
    (tokens : Tokens xs) :
    cmd.spec = run w env cmd.pending cmd.loc cmd.following (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .letVar :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed,run,args,rest,←tokens.source,split_spaces]
  rfl

theorem explicit (cmd : Command w env)
    (start : handler (body cmd.row) = .letVar)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.let s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens⟩ := Control.starts (k:=.letVar) cmd.ok start
  rw [explicitSpec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have input := Expression.keyword cmd.ok first
  have tail := Tail.start cmd.ok
  rw [first] at tail
  have cost := skipNext tail
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs) (by unfold Statement.reserve at enough;omega)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=136) cur scratch
    (dst:=textpc%L.assign) (textstep%L.let _) j
  rw [eq]
  exact assign h (by unfold Statement.reserve at enough;have := Evaluation.bound input;omega)

end GWBasic.Proofs.Text.Assignment
