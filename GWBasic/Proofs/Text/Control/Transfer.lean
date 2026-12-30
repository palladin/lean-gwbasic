import GWBasic.Proofs.Text.Control.Report
import GWBasic.Proofs.Text.Control.Begin
import GWBasic.Proofs.Text.Control.Jump

/-! Entering a nonempty program issues one checkBreak request before
executing the first statement. An empty program returns immediately. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared splitGas transfer encoded map_output Context)
open Kraken.AArch64 (MachineState XReg)

variable {w packed : Spec.Workspace} {env : Runtime} {pre post : List Row}
  {r : Row} {n gas : Nat} {s : CPU.State} {m : MachineState} {P : Invariant}

theorem breakSpec (w : Spec.Workspace) (env : Runtime) (loc : Option Nat) :
    let st := env.state w (.interrupted loc)
    Spec.Session.transition .terminal {state:=.running st,env} =
      Spec.Session.lift env (Spec.report .terminal st loc .stopped) := by
  intro st
  change mapNext _ (mapNext _ (Spec.report .terminal st loc .stopped)) = _
  rw [Interactive.Entry.Flow.report_spec _ _ _ (.inl (by decide)),Entry.Display.start_spec]
  unfold Spec.Session.lift Spec.emit
  simp only [map_output]
  rfl

theorem break_correct (live : Live w env packed textpc%L.Linterrupt s m)
    (mode : s.get .X24 = 1) (value : s.get .X12 = .ofNat 64 n) (small : n ≤ 65529)
    (column : s.get .X13 = .ofNat 64 env.column) :
    Matches (Related P) (Spec.Session.transition .terminal (breaking w env n))
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  obtain ⟨u,rep,upper,path⟩ := Statement.on_break live.here.rep (Console.statementSlice-1)
  have reached := live.move (Frame.refl (rs := [])) rep upper
  change Matches _ _ (Console.cycle .terminal (Console.statementSlice-1+1) (.running none m))
  rw [show Spec.Session.transition .terminal (breaking w env n) = _ from breakSpec w env (some n),path]
  exact signal_break.reportAt (d:=.stopped) (env.state w (.interrupted (some n))) (.inl (by decide))
    reached (.stored mode value small) env.bound column (by decide)

theorem directBreak (saved : Saved w env packed s m) (work : Statement.Work w env packed s)
    (here : Reader.Result s m textpc%L.Linterrupt s m) :
    Matches (Related P) (Spec.Session.transition .terminal (Statement.breaking w env))
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  obtain ⟨u,rep,upper,path⟩ := Statement.on_break here.rep (Console.statementSlice-1)
  have reached := (Live.direct saved work here).move (Frame.refl (rs:=[])) rep upper
  change Matches _ _ (Console.cycle .terminal (Console.statementSlice-1+1) (.running none m))
  rw [show Spec.Session.transition .terminal (Statement.breaking w env) = _ from breakSpec w env none,path]
  exact signal_break.reportAt (d:=.stopped) (env.state w (.interrupted none)) (.inr rfl)
    reached (.direct work.direct) env.bound work.column (by decide)

theorem atLine (line : AtLine w env packed pre r post textpc%L.nextStatement s m)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s) (pending : Spec.Pending)
    (enough : 2 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.beginLine .terminal (env.state w pending)
      (r.source :: post.map Row.source))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨u,path,cont,stop⟩ := line.poll (env:=env) column frames enough
  rw [path]
  apply Matches.request
  intro answer
  cases answer
  · exact .next (.program cont)
  · exact .next (.program stop)

theorem enter (live : Live w env packed textpc%L.enterRecord s m)
    (p : Position w packed pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s)
    (pending : Spec.Pending) (budget : 13779 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.beginLine .terminal (env.state w pending)
      (r.source :: post.map Row.source))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,ge,fr,line,run⟩ := Enter.record live p base num (need := 2) budget
  rw [run]
  exact atLine line ((fr.reg _ (by decide)).trans column) (frames.same fr.mem) pending ge

theorem beginLine (live : Live w env packed textpc%L.beginLine s m)
    (p : Position w packed pre post) (base : s.get .X10 = .ofNat 64 (address pre))
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w packed env.stack s) (normal : s.get .X24 ≠ 2#64)
    (pending : Spec.Pending) (budget : 13787 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.beginLine .terminal (env.state w pending)
      (post.map Row.source))) (Console.cycle .terminal gas (.running none m)) := by
  cases post with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 2
    obtain ⟨t,u,fr,here,run⟩ := Begin.finished live p base k
    rw [run]
    exact (promptAt env here ((fr.reg _ (by decide)).trans column)
      (by rw [fr.reg _ (by decide)];exact normal) (gas := k) (by omega)).matches
  | cons r rs =>
    obtain ⟨k,rfl⟩ := splitGas gas 8
    obtain ⟨t,u,fr,here,pos,val,run⟩ := Begin.load live p base k
    rw [run]
    exact enter here p pos val ((fr.reg _ (by decide)).trans column) (frames.same fr.mem) pending (by omega)

theorem directJump (live : Live w env packed textpc%L.seekLine s m)
    (ctx : Statement.Work w env packed s) (number : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529)
    (pending : Spec.Pending) (body : Spec.Code) (budget : 677098 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.jump .terminal (env.state w pending)
      ⟨none,body,[]⟩ n)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,fr,here,start⟩ := seekDirect live ctx.direct k
  obtain ⟨pc,g,t,u,ge,kept,found,target,path⟩ := seekTarget here ((fr.reg _ (by decide)).trans number)
    small (need := 13779) (gas := k) (by omega)
  have saved := (fr.weaken (by simp)).trans kept
  rw [start,path,Spec.jump]
  generalize w.target n = result at target ⊢
  cases target with
  | missing num =>
    exact signal_undefined.reportAt (d:=.undefinedLine) (env.state w pending) (.inr rfl)
      found (.direct ((saved.reg _ (by decide)).trans ctx.direct)) env.bound
      ((saved.reg _ (by decide)).trans ctx.column) (by omega)
  | found position pos val =>
    exact enter found position pos val ((saved.reg _ (by decide)).trans ctx.column)
      (ctx.frames.same saved.mem) pending ge

end GWBasic.Proofs.Text.Control
