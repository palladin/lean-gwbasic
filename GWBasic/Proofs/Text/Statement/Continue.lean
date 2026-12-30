import GWBasic.Proofs.Text.Statement.Tick

/-! A direct statement can suspend at a break check, then resume on
the suffix of the same line. A break does not consume any more input. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (Frame Context located)
open Kraken.AArch64 (MachineState XReg)

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}
variable {s t : CPU.State} {m u : MachineState} {pc pc' : Int64} {row : Fragment}

def continuing (w : Spec.Workspace) (env : Runtime) (row : Fragment) :
    Spec.Session.Context := {env,state := .running (env.state w (.statement row.position))}

def breaking (w : Spec.Workspace) (env : Runtime) : Spec.Session.Context :=
  {env,state := .running (env.state w (.interrupted none))}

structure Place (w : Spec.Workspace) (env : Runtime) (packed : Spec.Workspace)
    (row : Fragment) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  saved : Saved w env packed s m
  work : Work w env packed s
  here : Reader.Result s m pc s m
  buffer : bytesAt s 61440 (code row.origin ++ [0])
  ok : Interactive.Entry.Store.Extended.CodeOK row.encoded.body
  cursor : Cursor row.stop row.bytes s
  free : row.bytes.headD 0 ≠ 32

theorem Place.move {rs : List XReg} (place : Place w env packed row pc s m)
    (actual : Block.Represents (located pc' t) u)
    (fr : Frame s t rs) (only : ∀ r ∈ rs, r = .X30)
    (kept : CPU.PreservesUpper m.data u.data) :
    Place w env packed row pc' t u := by
  have reached := place.here.advance actual kept (fun _ _ _ _ => by rw [CPU.State.read,fr.mem];rfl)
  have same (r : XReg) (ne : r ≠ .X30) : t.get r = s.get r :=
    fr.reg r (fun h => ne (only r h))
  have ctx := place.work.move fr
    (by intro h;have := only _ h;contradiction) (by intro h;have := only _ h;contradiction)
    (by intro h;have := only _ h;contradiction) (by intro h;have := only _ h;contradiction)
  have cur := place.cursor
  exact ⟨place.saved.unchanged reached.memory,ctx,
    ⟨actual,reached.base,reached.stack,reached.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩,
    place.buffer.same fr.mem,place.ok,
    ⟨cur.fits,cur.size,cur.data.same fr.mem,(same _ (by decide)).trans cur.ptr,
      (same _ (by decide)).trans cur.head⟩,place.free⟩

inductive Suspended : Spec.Session.Context → MachineState → Prop where
  | next {w env packed row s m : _} (place : Place w env packed row textpc%L.nextStatement_4 s m) :
      Suspended (continuing w env row) m
  | stop {w : _} {env : Runtime} {packed s m : _} (saved : Saved w env packed s m)
      (work : Work w env packed s) (here : Reader.Result s m textpc%L.Linterrupt s m) :
      Suspended (breaking w env) m

theorem Place.poll {gas} (place : Place w env packed row textpc%L.nextStatement s m)
    (enough : 2 ≤ gas) :
    ∃ u, Console.cycle .terminal gas (.running none m) = checked u ∧
      Suspended (continuing w env row) u ∧ Suspended (breaking w env) (interrupt u) := by
  obtain ⟨t,u,fr,rep,kept,path⟩ := tick place.here.rep enough
  have p := place.move rep fr (by simp) kept
  have here : Reader.Result t (interrupt u) textpc%L.Linterrupt t (interrupt u) :=
    ⟨interrupted rep,p.here.base,p.here.stack,p.here.slot,
      ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
  exact ⟨u,path,.next p,.stop (p.saved.unchanged
    (show Preserved t u t (interrupt u) from ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩)) p.work here⟩

theorem Place.resume (p : Place w env packed row textpc%L.nextStatement_4 s m) :
    ∃ cmd : Direct w env packed,
      Spec.Session.transition .terminal (continuing w env row) = cmd.spec ∧
      Console.cycle .terminal Console.statementSlice (.running none m) = cmd.run := by
  obtain ⟨a,rep,upper,branch⟩ := Statement.resume p.here.rep (Console.statementSlice-1)
  have start := p.move rep (Frame.refl (rs := [])) (by simp) upper
  have budget : reserve + 122 + 12 * row.bytes.length ≤ Console.statementSlice-1 := by
    have := start.cursor.fits
    have := start.cursor.size
    unfold reserve Console.statementSlice
    omega
  obtain ⟨g,t,u,ge,fr,cursor,actual,kept,path⟩ := Separators.loop start.cursor start.free rep
    start.here.base start.saved.persistent.scratch budget
  have result : Reader.Result t u (handler (body row)).pc t u := by
    exact ⟨actual,kept.base.trans start.here.base,kept.stack.trans start.here.stack,
      (kept.memory _ _ (by decide) (by decide) (by decide)).trans start.here.slot,
      ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
  exact ⟨⟨.statement row.position,row,p.ok,g,t,u,ge,kept.saved start.saved fr.mem,
    p.work.move fr,p.buffer.same fr.mem,cursor,result,kept.empty⟩,rfl,branch.trans path⟩

end GWBasic.Proofs.Text.Statement
