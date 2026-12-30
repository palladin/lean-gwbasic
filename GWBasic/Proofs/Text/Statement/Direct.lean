import GWBasic.Proofs.Text.Frames

/-! Synchronize direct execution after command entry. The source
dispatcher sees the full line. The machine is at the selected handler
with X4 at the first non-separator token and X1 holding its tag. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (Frame located Context)
open Kraken.AArch64 (MachineState XReg)

structure Work (w : Spec.Workspace) (env : Runtime) (packed : Spec.Workspace) (s : CPU.State) : Prop where
  stored : Stored packed s
  limit : s.get .X11 = .ofNat 64 (1024 + Spec.used packed.lines)
  direct : s.get .X24 = 0
  column : s.get .X13 = .ofNat 64 env.column
  frames : Frames.Represents w packed env.stack s

theorem Work.initial {s w packed n} {env : Spec.Environment} (ctx : Context packed n s) :
    Work w (.initial env) packed s :=
  ⟨ctx.stored,ctx.limit,ctx.direct,ctx.column,.empty ctx.empty⟩

theorem Work.move {s t w packed env rs} (ctx : Work w env packed s) (fr : Frame s t rs)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (col : XReg.X13 ∉ rs := by decide) :
    Work w env packed t := by
  have limit := (fr.reg _ last).trans ctx.limit
  exact ⟨Interactive.Entry.transfer ctx.stored fr.mem (fr.reg _ curr) limit,limit,
    (fr.reg _ mode).trans ctx.direct,(fr.reg _ col).trans ctx.column,ctx.frames.same fr.mem⟩

def reserve := 132000000

structure Direct (w : Spec.Workspace) (env : Runtime) (packed : Spec.Workspace) where
  pending : Spec.Pending
  row : Fragment
  ok : Interactive.Entry.Store.Extended.CodeOK row.encoded.body
  gas : Nat
  cpu : CPU.State
  machine : MachineState
  enough : reserve ≤ gas
  saved : Saved w env packed cpu machine
  work : Work w env packed cpu
  buffer : bytesAt cpu 61440 (code row.origin ++ [0])
  cursor : Cursor (61440 + (code row.origin).length) (body row) cpu
  here : Reader.Result cpu machine (handler (body row)).pc cpu machine
  scratch : Mem.loadBytes machine.data.dmem 65944 8 = some Zero.bytes

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

def Direct.spec (cmd : Direct w env packed) :=
  Spec.Session.dispatch .terminal env (env.state w cmd.pending)
    ⟨none,cmd.row.source.body,[]⟩

def Direct.run (cmd : Direct w env packed) :=
  Console.cycle .terminal cmd.gas (.running none cmd.machine)

theorem direct {env : Spec.Environment} {s m line} (c : AtCommand packed s m line)
    (mode : c.scanner.number = none) (before : Saved w env packed s m) :
    ∃ cmd : Direct w (.initial env) packed, c.spec w env = cmd.spec ∧ c.run = cmd.run := by
  have rep := c.rep
  rw [destination,mode] at rep
  have h := c.selected.staged
  rw [mode] at h
  have cur := Cursor.initial h
  have saved := before.selected c
  have budget : reserve + 122 + 12 * (Interactive.Entry.afterSpaces (bytes c.source)).length ≤
      c.selected.gas := by
    have := Statement.length (bytes c.source)
    have bound := bytes_fit c.source
    have available := c.selected.enough
    have cap : reserve + 122 + 12 * 1275 ≤ Text.remaining := by decide
    omega
  obtain ⟨g,t,u,ge,fr,cursor,actual,kept,path⟩ := Separators.loop cur (Separators.free _)
    rep c.here.base saved.persistent.scratch budget
  rw [Separators.skip_spaces] at cursor actual
  let row : Row := ⟨65535,c.source.text,c.source.tape.legal⟩
  have encoded : code row = bytes c.source := Record.encoded c
  have selected : body (.whole row) = skip (bytes c.source) := congrArg skip encoded
  have result : Reader.Result t u (handler (body (.whole row))).pc t u := by
    refine ⟨?_,kept.base.trans c.here.base,kept.stack.trans c.here.stack,?_,
      ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
    · rw [selected]; exact actual
    · rw [kept.memory _ _ (by decide) (by decide) (by decide), c.here.slot]
  refine ⟨⟨.submit line, .whole row, Record.body_ok c,g,t,u,ge,kept.saved saved fr.mem,
    (Work.initial (w:=w) (env:=env) h.toContext).move fr,?_,?_,result,kept.empty⟩,?_,path⟩
  · change bytesAt t 61440 (code row ++ [0])
    rw [encoded]; exact h.buffer.same fr.mem
  · change Cursor (61440 + (code row).length) (body (.whole row)) t
    rw [selected,encoded]; exact cursor
  · rw [AtCommand.spec,classified,mode,token_source c.source]; rfl

end GWBasic.Proofs.Text.Statement
