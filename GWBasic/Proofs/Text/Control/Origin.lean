import GWBasic.Proofs.Text.Control.StoredGoTo
import GWBasic.Proofs.Text.Control.Clear

/-! Registers recording whether a command is direct or stored.
Changing variables does not move the current program record. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located Context encoded)
open Kraken.AArch64 (MachineState XReg)

inductive Origin (w shadow : Spec.Workspace) (s : CPU.State) : Option Nat → List Spec.Line → Prop where
  | direct (mode : s.get .X24 = 0) : Origin w shadow s none []
  | stored {pre r post} (position : Position w shadow pre (r::post))
      (base : s.get .X10 = .ofNat 64 (address pre)) (mode : s.get .X24 = 1)
      (number : s.get .X12 = .ofNat 64 r.number) :
      Origin w shadow s (some r.number) (post.map Row.source)

structure Active (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (loc : Option Nat) (lines : List Spec.Line) (pc : Int64) (s : CPU.State) (m : MachineState)
    (sp : Nat := 262144) : Prop extends Live w env shadow pc s m sp where
  origin : Origin w shadow s loc lines
  column : s.get .X13 = .ofNat 64 env.column
  frames : Frames.Represents w shadow env.stack s

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {rs : List XReg} {P : Invariant} {gas n : Nat}

theorem Origin.normal (h : Origin w shadow s loc lines) : s.get .X24 ≠ 2#64 := by
  cases h with
  | direct mode | stored _ _ mode _ => rw [mode];decide

theorem Origin.keep {v packed : Spec.Workspace} (h : Origin w shadow s loc lines)
    (mode : t.get .X24 = s.get .X24) (number : t.get .X12 = s.get .X12) (base : t.get .X10 = s.get .X10)
    (src : v.lines = w.lines := by rfl) (mem : packed.lines = shadow.lines := by rfl) :
    Origin v packed t loc lines := by
  cases h with
  | direct d => exact .direct (mode.trans d)
  | stored p b d n =>
    exact .stored ⟨src.trans p.source,mem.trans p.storage⟩ (base.trans b) (mode.trans d) (number.trans n)

theorem Active.direct (saved : Saved w env shadow s m) (ctx : Statement.Work w env shadow s)
    (here : Reader.Result s m pc s m) : Active w env shadow none [] pc s m :=
  ⟨Live.direct saved ctx here,.direct ctx.direct,ctx.column,ctx.frames⟩

theorem Active.context {sp} (h : Active w env shadow none [] pc s m sp) :
    Statement.Work w env shadow s := by
  cases h.origin with
  | direct mode =>
    exact ⟨h.stored,by rw [←program_size];exact h.limit,mode,h.column,h.frames⟩

theorem Running.active (cmd : Running w env shadow) :
    Active w env shadow (some cmd.row.origin.number) (cmd.post.map Row.source)
      (Statement.handler (Statement.body cmd.row)).pc cmd.cpu cmd.machine :=
  ⟨cmd.live,.stored cmd.position cmd.base cmd.mode cmd.number,cmd.column,cmd.frames⟩

theorem Active.keep {sp sp'} (h : Active w env shadow loc lines pc s m sp) (fr : Frame s t rs)
    (live : Live w env shadow dst t u sp')
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    Active w env shadow loc lines dst t u sp' :=
  ⟨live,h.origin.keep (fr.reg _ mode) (fr.reg _ number) (fr.reg _ base),
    (fr.reg _ column).trans h.column,h.frames.same fr.mem⟩

theorem Active.clear (h : Active w env shadow loc lines pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.clearRun
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : Interactive.Entry.Store.Extended.region.cut dst = true := by decide +kernel) :
    ∃ t u, Active (fresh w) env.clear (fresh shadow) loc lines dst t u ∧ t.get .X17 = s.get .X17 ∧
      Console.cycle .terminal (gas+1833) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,u,live,empty,reg,path⟩ := Clear.call h.toLive bl gas ordinary cut
  exact ⟨t,u,⟨live,h.origin.keep (reg _ (by decide)) (reg _ (by decide)) (reg _ (by decide)),
    (reg _ (by decide)).trans h.column,.empty empty⟩,reg _ (by decide),path⟩

theorem Active.jump (h : Active w env shadow loc lines textpc%L.seekLine s m)
    (number : s.get .X17 = .ofNat 64 n) (small : n ≤ 65529)
    (pending : Spec.Pending) (body : Spec.Code) (enough : 677100 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.jump .terminal (env.state w pending)
      ⟨loc,body,lines⟩ n)) (Console.cycle .terminal gas (.running none m)) := by
  cases h.origin with
  | direct _ => exact directJump h.toLive h.context number small pending body (by omega)
  | stored pos base mode cur =>
    exact storedJump h.toLive pos base mode cur h.column h.frames number small pending body enough

theorem Active.syntaxError {sp} (repair : Correction P)
    (h : Active w env shadow loc lines textpc%L.syntax s m sp)
    (pending : Spec.Pending) (enough : 2000000 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  cases h.origin with
  | direct _ => exact Statement.Exit.syntax_error h.saved h.context h.here (gas:=gas) (by omega)
  | stored pos _ mode cur => exact repair (env.state w pending) h.toLive pos mode cur env.bound h.column enough

open Interactive.Entry.Extended.Diagnostic in
theorem signal_file : Signal textpc%L.fileError (encoded "File not found") :=
  signal (next := textpc%L.fileError_4) (start := textpc%L.fileError_8) (last := textpc%L.fileError_120)
    (fun _ s => more (textstep%Statement.L.fileError s)) (fun _ s => more (textstep%Statement.L.fileError_4 s))
    (Message.append (b := textpc%L.fileError_64)
      (xs := "File no".toUTF8.data.toList) (ys := "t found".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes)) (fun _ s => more (textstep%Statement.L.fileError_120 s))

theorem Active.fileError (h : Active w env shadow loc lines textpc%L.fileError s m)
    (pending : Spec.Pending) (enough : 211 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.report .terminal (env.state w pending) loc .file))
      (Console.cycle .terminal gas (.running none m)) := by
  cases h.origin with
  | direct mode =>
    exact signal_file.reportAt (d:=.file) (env.state w pending) (.inr rfl) h.toLive
      (.direct mode) env.bound h.column enough
  | stored pos _ mode cur =>
    exact signal_file.reportAt (d:=.file) (env.state w pending) (.inl (by decide)) h.toLive
      (.stored mode cur (h.toLive.recordAt pos).small) env.bound h.column enough

end GWBasic.Proofs.Text.Control
