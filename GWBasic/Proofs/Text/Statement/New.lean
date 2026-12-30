import GWBasic.Proofs.Text.Statement.EndLine

/-! NEW rewinds the program end and current line, clears the variables
and returns to the editor. No old program byte needs to be overwritten. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (Context get_put located splitGas)
open Kraken.AArch64 (MachineState)

variable {w : Spec.Workspace} {env : Spec.Environment} {packed : Spec.Workspace}

theorem internal_cycle {m u : MachineState}
    (step : Console.transition .terminal ImageIndex.code ImageIndex.poll m = .ok (.internal,u))
    (gas : Nat) :
    Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  rw [Block.physical_eq, Block.physical_eq, Block.physical, advance, step]
  rfl

verify_text L.eraseProgram .. L.eraseProgram_12

private def rewind (s : CPU.State) :=
  ((s.put .X11 1024).put .X9 0).put .X30 textpc%L.eraseProgram_12

theorem erase {env : Runtime} {s m gas} (live : Control.Live w env packed textpc%L.eraseProgram s m)
    (column : s.get .X13 = .ofNat 64 env.column) (normal : s.get .X24 ≠ 2#64)
    (enough : 1870 ≤ gas) :
    Returned (env.clear.prompt {}) (Console.cycle .terminal gas (.running none m)) := by
  have here := live.here
  have saved := live.saved
  obtain ⟨g,rfl⟩ := splitGas gas 1832
  obtain ⟨a,limit,first,ha⟩ := Block.single here.rep
    (by change (textpc%L.eraseProgram : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.eraseProgram s)
  obtain ⟨b,current,second,hb⟩ := Block.single first
    (by change (textpc%L.eraseProgram_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.eraseProgram_4 _)
  obtain ⟨c,call,third,hc⟩ := Block.single second
    (by change (textpc%L.eraseProgram_8 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.eraseProgram_8 _)
  have before := (ha.trans hb).trans hc
  have link : CPU.returnPC (rewind s) .X30 = textpc%L.eraseProgram_12 := by
    rw [CPU.returnPC,rewind,get_put,ite_eq_left rfl]; rfl
  obtain ⟨t,d,ret,wr,reset,clear⟩ := Zero.wipe (s := rewind s) third
    (before.base.trans here.base) (saved.variables.slots.keep before) (g+1) link (by decide +kernel)
  obtain ⟨u,jump,rep,last⟩ := Block.single ret
    (by change (textpc%L.eraseProgram_12 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.eraseProgram_12 t)
  have changed := (reset.before before).after last
  obtain ⟨stored,limit',types⟩ := Zero.Wiped.saved (ls := []) (n := 0) wr (by decide)
    (by simp [rewind,get_put]) (by simp [rewind,get_put]) bytesAt.nil (live.stored.idle.same rfl)
  have atOk : Control.Live {} env.clear {} textpc%L.ok t u :=
    ⟨saved.cleared stored Table.empty rfl types changed,stored,limit',
     ⟨rep, changed.base.trans here.base, changed.stack.trans here.stack,
      (changed.memory _ _ (by decide) (by decide) (by decide) (by decide)).trans here.slot,
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩⟩
  have run := (internal_cycle limit (g+1831)).trans ((internal_cycle current (g+1830)).trans
    ((internal_cycle call (g+1829)).trans (clear.trans (internal_cycle jump g))))
  rw [run]
  apply Control.promptAt env.clear atOk _ _ (by omega)
  · rw [wr.reg _ (by decide)]
    change ((rewind s).put .X27 912).get .X13 = _
    simp [rewind,get_put,column,Runtime.clear]
  · rw [wr.reg _ (by decide)]
    change ((rewind s).put .X27 912).get .X24 ≠ _
    simp [rewind,get_put,normal]

end GWBasic.Proofs.Text.Statement
