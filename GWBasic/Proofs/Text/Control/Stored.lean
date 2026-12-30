import GWBasic.Proofs.Text.Control.Enter
import GWBasic.Proofs.Text.Statement.Continue

/-! Synchronization at a stored-line poll. The source cursor contains
the remaining source lines. X10 identifies their packed predecessor. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry (Frame located get_put afterSpaces)
open Kraken.AArch64 (MachineState XReg)

structure AtStatement (w : Spec.Workspace) (env : Spec.Environment) (packed : Spec.Workspace)
    (pre : List Row) (row : Statement.Fragment) (post : List Row) (pc : Int64)
    (s : CPU.State) (m : MachineState) : Prop where
  live : Live w env packed pc s m
  position : Position w packed pre (row.origin::post)
  base : s.get .X10 = .ofNat 64 (address pre)
  number : s.get .X12 = .ofNat 64 row.origin.number
  mode : s.get .X24 = 1
  cursor : Statement.Cursor (stop pre row.origin) (afterSpaces row.bytes) s

def cursor (r : Statement.Fragment) (post : List Row) : Spec.Cursor :=
  ⟨some r.origin.number,r.source.body,post.map Row.source⟩

def continuing (w : Spec.Workspace) (env : Runtime) (r : Statement.Fragment) (post : List Row) :
    Spec.Session.Context := {env,state := .running (env.state w (.statement (cursor r post)))}

def breaking (w : Spec.Workspace) (env : Runtime) (n : Nat) :
    Spec.Session.Context := {env,state := .running (env.state w (.interrupted (some n)))}

inductive Suspended : Spec.Session.Context → MachineState → Prop where
  | next {w} {env : Runtime} {packed pre r post s m}
      (line : AtStatement w env packed pre r post textpc%L.nextStatement_4 s m)
      (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s) :
      Suspended (continuing w env r post) m
  | stop {w} {env : Runtime} {packed s m n} (live : Live w env packed textpc%L.Linterrupt s m)
      (mode : s.get .X24 = 1) (value : s.get .X12 = .ofNat 64 n) (small : n ≤ 65529)
      (column : s.get .X13 = .ofNat 64 env.column) :
      Suspended (breaking w env n) m

variable {w packed : Spec.Workspace} {env : Runtime} {pre post : List Row}
  {r : Statement.Fragment} {s : CPU.State} {m : MachineState} {gas : Nat}

theorem AtStatement.poll (line : AtStatement w env packed pre r post textpc%L.nextStatement s m)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s) (enough : 2 ≤ gas) :
    ∃ u, Console.cycle .terminal gas (.running none m) = Statement.checked u ∧
      Suspended (continuing w env r post) u ∧ Suspended (breaking w env r.origin.number) (Statement.interrupt u) := by
  obtain ⟨t,u,fr,rep,kept,path⟩ := Statement.tick line.live.here.rep enough
  have work := line.live.move fr rep kept
  have cur := line.cursor
  have p : AtStatement w env packed pre r post textpc%L.nextStatement_4 t u :=
    ⟨work,line.position,(fr.reg _ (by decide)).trans line.base,(fr.reg _ (by decide)).trans line.number,
      (fr.reg _ (by decide)).trans line.mode,cur.fits,cur.size,cur.data.same fr.mem,
      (fr.reg _ (by decide)).trans cur.ptr,(fr.reg _ (by decide)).trans cur.head⟩
  have onBreak := work.move (Frame.refl (rs := [])) (Statement.interrupted rep) (CPU.PreservesUpper.refl _)
  have col := (fr.reg _ (by decide)).trans column
  exact ⟨u,path,.next p col (frames.same fr.mem),
    .stop onBreak p.mode p.number (work.recordAt p.position).small col⟩

theorem AtLine.poll {l : Row} (line : AtLine w env packed pre l post textpc%L.nextStatement s m)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s) (enough : 2 ≤ gas) :
    ∃ u, Console.cycle .terminal gas (.running none m) = Statement.checked u ∧
      Suspended (continuing w env (.whole l) post) u ∧ Suspended (breaking w env l.number) (Statement.interrupt u) :=
  AtStatement.poll (env:=env) (r := .whole l) (pre := pre)
    ⟨line.live,line.position,line.base,line.number,line.mode,line.cursor⟩ column frames enough

/-- State at the selected handler after the next statement's dispatch. -/
structure Running (w : Spec.Workspace) (env : Runtime) (packed : Spec.Workspace) where
  pre : List Row
  row : Statement.Fragment
  post : List Row
  position : Position w packed pre (row.origin::post)
  ok : CodeOK row.encoded.body
  gas : Nat
  cpu : CPU.State
  machine : MachineState
  enough : Statement.reserve ≤ gas
  live : Live w env packed (Statement.handler (Statement.body row)).pc cpu machine
  base : cpu.get .X10 = .ofNat 64 (address pre)
  number : cpu.get .X12 = .ofNat 64 row.origin.number
  mode : cpu.get .X24 = 1
  column : cpu.get .X13 = .ofNat 64 env.column
  frames : Frames.Represents w packed env.stack cpu
  cursor : Statement.Cursor (stop pre row.origin) (Statement.body row) cpu
  scratch : Mem.loadBytes machine.data.dmem 65944 8 = some Zero.bytes

def Running.positionAt (cmd : Running w env packed) : Spec.Cursor :=
  ⟨some cmd.row.origin.number,cmd.row.source.body,cmd.post.map Row.source⟩

def Running.spec (cmd : Running w env packed) :=
  Spec.Session.dispatch .terminal env (env.state w (.statement cmd.positionAt)) cmd.positionAt

def Running.run (cmd : Running w env packed) :=
  Console.cycle .terminal cmd.gas (.running none cmd.machine)

theorem AtStatement.resume (line : AtStatement w env packed pre r post textpc%L.nextStatement_4 s m)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s) :
    ∃ cmd : Running w env packed,
      Spec.Session.transition .terminal (continuing w env r post) = cmd.spec ∧
      Console.cycle .terminal Console.statementSlice (.running none m) = cmd.run := by
  obtain ⟨a,rep,upper,branch⟩ := Statement.resume line.live.here.rep (Console.statementSlice-1)
  have start := line.live.move (Frame.refl (rs := [])) rep upper
  have budget : Statement.reserve + 122 +
      12 * (afterSpaces r.bytes).length ≤ Console.statementSlice-1 := by
    have := line.cursor.fits
    have := line.cursor.size
    unfold Statement.reserve Console.statementSlice
    omega
  obtain ⟨g,t,u,ge,fr,cur,actual,kept,path⟩ := Statement.Separators.loop line.cursor
    (Statement.Separators.free _) rep start.here.base start.saved.persistent.scratch budget
  rw [Statement.Separators.skip_spaces] at cur actual
  have limit := (fr.reg _ (by decide)).trans start.limit
  have live : Live w env packed (Statement.handler (Statement.body r)).pc t u :=
    ⟨kept.saved start.saved fr.mem,
     Interactive.Entry.transfer start.stored fr.mem (fr.reg _ (by decide))
      (by rw [←program_size];exact limit),limit,
      ⟨actual,kept.base.trans start.here.base,kept.stack.trans start.here.stack,
       (kept.memory _ _ (by decide) (by decide) (by decide)).trans start.here.slot,
       ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  exact ⟨⟨pre,r,post,line.position,(start.recordAt line.position).ok.sub r.suffix.subset,g,t,u,ge,live,
      (fr.reg _ (by decide)).trans line.base,(fr.reg _ (by decide)).trans line.number,
      (fr.reg _ (by decide)).trans line.mode,(fr.reg _ (by decide)).trans column,
      frames.same fr.mem,cur,kept.empty⟩,rfl,branch.trans path⟩

end GWBasic.Proofs.Text.Control
