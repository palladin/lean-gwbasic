import GWBasic.Proofs.Text.Screen.Bar
import GWBasic.Proofs.Text.Screen.Device
import GWBasic.Proofs.Text.Prefix

/-! The two screen-clearing paths have different effects and costs.
Both preserve the current BASIC line and the statement cursor. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Extended.Diagnostic

theorem emitAt {cost : Nat} {bs : List UInt8}
    (h : Active w env shadow loc lines pc s m) (fr : Frame s t regs)
    (path : exec cost pc s = output bs (exec 0 dst t)) (left : Nat) :
    ∃ b, Active w env shadow loc lines dst t b ∧
      Console.cycle .terminal (left+cost) (.running none m) =
        output bs (Console.cycle .terminal left (.running none b)) := by
  obtain ⟨b,rep,kept,_,same⟩ := Block.append (region := region) (g := cost)
    (dst := located dst t) (bs := bs) h.here.rep path left
  exact ⟨b,h.keep fr (h.toLive.move fr rep kept),same⟩

def erase (onBar : Bool) (rest : Cycle State) : Cycle State :=
  if onBar then clear rest else output "\x1b[2J\x1b[H".toUTF8.data.toList rest

def cost (onBar : Bool) := if onBar then 3 else 22

theorem display (h : Active w env shadow loc lines (clearAt onBar) s m) (gas : Nat) :
    ∃ t b, Frame s t regs ∧ Active w env shadow loc lines textpc%L.afterStatement t b ∧
      Console.cycle .terminal (gas+cost onBar) (.running none m) =
        erase onBar (Console.cycle .terminal gas (.running none b)) := by
  cases onBar with
  | true =>
    obtain ⟨t,b,fr,rep,kept,same⟩ := visible h.here.rep gas
    exact ⟨t,b,fr,h.keep fr (h.toLive.move fr rep kept),same⟩
  | false =>
    obtain ⟨t,fr,path⟩ := clear_message.frame s 1
    rw [more (gas := 0) (textstep%L.clearWithoutBar_56 t)] at path
    obtain ⟨b,last,same⟩ := emitAt (pc := textpc%L.clearWithoutBar) h fr path gas
    exact ⟨t,b,fr,last,same⟩

abbrev pageRegs := XReg.X13 :: regs

theorem page (h : Active w env shadow loc lines textpc%L.clearPage s m) (gas : Nat) :
    ∃ t b, Frame s t pageRegs ∧ Active w env.reset shadow loc lines textpc%L.afterStatement t b ∧
      Console.cycle .terminal (gas+cost env.keyBar+3) (.running none m) =
        erase env.keyBar (Console.cycle .terminal gas (.running none b)) := by
  let a := s.put .X13 0
  have fr : Frame s a pageRegs := Frame.refl.put (by decide)
  obtain ⟨v,step,first,kept⟩ := Block.single h.here.rep
    (by change (textpc%L.clearPage : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.clearPage s)
  have started : Active w env.reset shadow loc lines textpc%L.clearPage_4 a v :=
    ⟨h.toLive.move fr first kept,h.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide))
      (fr.reg _ (by decide)),by simp [a,get_put,Runtime.reset,Runtime.move],h.frames.same fr.mem⟩
  have bar : Mem.loadBytes v.data.dmem 65968 8 = some ((flag env.keyBar).toBytes 8) := by
    have val : HasWord v.data 65968 (if env.keyBar then 0 else 1) := started.saved.persistent.bar
    cases e : env.keyBar <;> rw [e] at val <;> exact val
  obtain ⟨u,last,upper,same⟩ := select started.here.rep started.here.base bar (gas+cost env.keyBar)
  have reg : Frame a (a.put .X0 (flag env.keyBar)) regs := Frame.refl.put (by decide)
  have read := started.keep reg (started.toLive.move reg last upper)
  obtain ⟨t,b,tail,active,out⟩ := display read gas
  exact ⟨t,b,fr.trans ((reg.trans tail).weaken (by decide)),active,(Statement.internal_cycle step _).trans (same.trans out)⟩

end GWBasic.Proofs.Text.Screen
