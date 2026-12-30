import GWBasic.Proofs.Text.Control.Live
import GWBasic.Proofs.Text.Runtime
import GWBasic.Proofs.Interactive.Control.Messages
import GWBasic.Proofs.Interactive.Display.Newline

/-! The prompt is reachable from a direct or stored statement. X24
equals 2 only on the separate line correction path. -/

namespace GWBasic.Proofs.Text

def Statement.prompt (w : Spec.Workspace) (env : Spec.Environment) : Core.Cycle Spec.Session.Context :=
  Core.output [79,107,13,10] (.pure (.next (editing w env ⟨.editing, []⟩)))

def Runtime.prompt (rt : Runtime) (w : Spec.Workspace) : Spec.Session.Transition :=
  Spec.Session.lift rt (Spec.prompt .terminal (rt.state w (.input [])))

end GWBasic.Proofs.Text

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared splitGas transfer)
open Interactive.Entry.Extended.Diagnostic
open Interactive.Entry.Display (newlineRegs)
open Kraken.AArch64 (MachineState XReg)

variable {w packed : Spec.Workspace} {env : Spec.Environment} {gas : Nat}
  {s t : CPU.State} {m u : MachineState}

abbrev promptRegs : List XReg := [.X0,.X30]

theorem prompt_body (column : s.get .X13 = 0) (gas : Nat) :
    ∃ t, Frame s t promptRegs ∧ exec (gas+18) textpc%L.ok_8 s =
      output [79,107,13,10] (exec gas textpc%L.ok_48 t) := by
  let a := s.put .X30 textpc%L.ok_12
  let b := compared a .X13 0
  let v := b.put .X30 textpc%L.ok_16
  have zero : b.equal = true := by simp [a,b,compared,get_put,column]
  have pre : exec (gas+18) textpc%L.ok_8 s = exec (gas+12) textpc%L.ok_16 v := by
    rw [more (textstep%L.ok_8 s),more (textstep%L.startLine a),more (textstep%L.startLine_4 b),
      zero,ite_eq_right (by decide),more (textstep%L.startLine_8 b)]
    have link : CPU.returnPC b .X30 = textpc%L.ok_12 := by
      change CPU.returnPC a .X30 = _
      rw [CPU.returnPC]; unfold a; rw [get_put,ite_eq_left rfl];rfl
    rw [link,more (textstep%L.ok_12 b),more (textstep%L.device_prompt v),CPU.returnPC]
    unfold v
    rw [get_put,ite_eq_left rfl]; rfl
  have fr : Frame s v promptRegs := (Frame.refl.put (by decide)).cmp.put (by decide)
  obtain ⟨t,keep,path⟩ := ok_message.frame v gas
  have last := fr.trans (keep.weaken (by decide))
  exact ⟨t,last,pre.trans path⟩

theorem prompt_bytes (column : s.get .X13 = 0) (normal : s.get .X24 ≠ 2#64) (gas : Nat) :
    ∃ t, Frame s t newlineRegs ∧ exec (gas+28) textpc%L.ok_8 s =
      output [79,107,13,10] (exec (gas+8) textpc%L.accept t) := by
  obtain ⟨t,last,path⟩ := prompt_body column (gas+10)
  have ne : (compared t .X24 2).equal = false := by simp [compared,last.reg _ (by decide : XReg.X24 ∉ promptRegs),normal]
  refine ⟨compared t .X24 2,last.cmp.weaken (by decide),path.trans ?_⟩
  rw [more (textstep%L.ok_48 t),more (textstep%L.ok_52 _),ne,ite_eq_left (by decide)]

theorem prompt {sp} (live : Live w env packed textpc%L.ok s m sp)
    (column : s.get .X13 = 0) (normal : s.get .X24 ≠ 2#64) (enough : 30 ≤ gas) :
    Returned (Statement.prompt w env) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 30
  obtain ⟨a,restored,step⟩ := Reader.restore_stack (gas := k+28) live.here
  let v := s.put .X0 262144
  have first : Frame s v newlineRegs := Frame.refl.put (by decide)
  obtain ⟨t,last,path⟩ := prompt_bytes (s := v) (by simp [v,get_put,column])
    (by simp [v,get_put,normal]) k
  obtain ⟨b,here,shown⟩ := Reader.emit_message restored (by decide +kernel) path
  have fr := first.trans last
  have limit : t.get .X11 = .ofNat 64 (1024 + Spec.used packed.lines) := by
    rw [fr.reg _ (by decide),live.limit,←program_size]
  have stored := transfer live.stored fr.mem (fr.reg _ (by decide)) limit
  obtain ⟨i,j,ready,kept,_,_,back⟩ := Reader.finishStored stored limit here (gas := k+8) (by omega)
  rw [step,shown,back]
  exact .prompt _ ready (live.saved.unchanged kept)

theorem promptAt {sp} (rt : Runtime) (live : Live w rt packed textpc%L.ok s m sp)
    (column : s.get .X13 = .ofNat 64 rt.column) (normal : s.get .X24 ≠ 2#64) (enough : 38 ≤ gas) :
    Returned (rt.prompt w) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 38
  obtain ⟨a,restored,step⟩ := Reader.restore_stack (gas := k+36) live.here
  let v := s.put .X0 262144
  have first : Frame s v newlineRegs := Frame.refl.put (by decide)
  obtain ⟨l,y,lo,start,fy,_⟩ := Interactive.Entry.Display.Extended.startCall
    textpc%L.ok_12 (k+24) rt.bound (s:=v) (by simp [v,get_put,column])
  obtain ⟨j,rfl⟩ := splitGas l 16
  let b := y.put .X30 textpc%L.ok_16
  obtain ⟨t,keep,path⟩ := ok_message.frame b (j+2)
  have last : Frame v t newlineRegs := (fy.put (by decide)).trans (keep.weaken (by decide))
  have fr := first.trans last
  have ne : (compared t .X24 2).equal = false := by
    simp [compared,fr.reg _ (by decide : XReg.X24 ∉ newlineRegs),normal]
  let r := compared t .X24 2
  have full : exec (k+36) textpc%L.ok_8 v = output (Entry.Display.margin rt.column ++ [79,107,13,10])
      (exec j textpc%L.accept r) := by
    have link : CPU.returnPC b .X30 = textpc%L.ok_16 := by
      rw [CPU.returnPC];unfold b;rw [get_put,ite_eq_left rfl];rfl
    change exec (k+35) textpc%L.startLine (v.put .X30 textpc%L.ok_12) = _ at start
    change exec (j+14) textpc%L.ok_16 b = _ at path
    rw [more (textstep%L.ok_8 v),start,more (textstep%L.ok_12 _),more (textstep%L.device_prompt b),
      link,path,more (textstep%L.ok_48 _),more (textstep%L.ok_52 _),ne,ite_eq_left (by decide),
      Interactive.Entry.Flow.output_append]
  obtain ⟨z,here,shown⟩ := Reader.emit_message restored (by decide +kernel) full
  have same : Frame s r newlineRegs := fr.cmp
  have limit : r.get .X11 = .ofNat 64 (1024 + Spec.used packed.lines) := by
    rw [same.reg _ (by decide),live.limit,←program_size]
  have stored := transfer live.stored same.mem (same.reg _ (by decide)) limit
  obtain ⟨i,u,ready,kept,_,_,back⟩ := Reader.finishStored stored limit here (gas := j) (by omega)
  rw [step,shown,back,Runtime.prompt,Spec.prompt,Entry.Display.start_spec,Spec.Session.lift,
    Entry.map_output,Entry.Flow.output_append]
  change Returned (output (Entry.Display.margin rt.column)
    (output [79,107,13,10] (.pure (.next (editing w rt ⟨.editing, []⟩))))) _
  rw [←Entry.Flow.output_append,←Entry.Flow.output_append]
  exact .prompt _ ready (live.saved.unchanged kept)

end GWBasic.Proofs.Text.Control
