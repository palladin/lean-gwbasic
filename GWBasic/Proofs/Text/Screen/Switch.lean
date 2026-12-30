import GWBasic.Proofs.Text.Screen.Page

/-! KEY writes the visibility flag before redrawing. Hiding the bar
also resets the terminal's scrolling region. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Extended.Diagnostic

theorem step (h : Active w env shadow loc lines pc s m) (fr : Frame s t regs)
    (action : Block.atInstruction pc s = .ok (.internal,located dst t)) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Active w env shadow loc lines dst t b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,actual,rep,kept⟩ := Block.single h.here.rep ordinary action
  exact ⟨b,h.keep fr (h.toLive.move fr rep kept),Statement.internal_cycle actual gas⟩

def switchAt (onBar : Bool) : Int64 :=
  if onBar then textpc%L.keyCommand_24 else textpc%L.hideBar_4

def switchCost (onBar : Bool) := if onBar then 2 else 11

def showKeys (onBar : Bool) (rest : Cycle State) : Cycle State :=
  if onBar then clear rest else output "\x1b[r\x1b[2J\x1b[H".toUTF8.data.toList rest

private theorem hidden (rest : Cycle State) :
    output "\x1b[r".toUTF8.data.toList (erase false rest) = showKeys false rest := by rfl

theorem switch (h : Active w env shadow loc lines (switchAt onBar) s m) (gas : Nat) :
    ∃ t b, Frame s t pageRegs ∧
      Active w ({env with keyBar := onBar} : Runtime).reset shadow loc lines textpc%L.afterStatement t b ∧
      Console.cycle .terminal (gas+cost onBar+3+switchCost onBar) (.running none m) =
        showKeys onBar (Console.cycle .terminal gas (.running none b)) := by
  cases onBar with
  | true =>
    obtain ⟨a,flagged,first⟩ := update (onBar := true) h nofun (gas+cost true+3+1)
    obtain ⟨v,start,second⟩ := step (pc := textpc%L.keyCommand_28) flagged .refl
      (textstep%L.keyCommand_28 s) (gas+cost true+3)
    obtain ⟨t,b,fr,last,same⟩ := page start gas
    exact ⟨t,b,fr,last,first.trans (second.trans same)⟩
  | false =>
    let x := s.put .X0 1
    have fr : Frame s x regs := Frame.refl.put (by decide)
    obtain ⟨a,moved,first⟩ := step (pc := textpc%L.hideBar_4) h fr
      (textstep%L.hideBar_4 s) (gas+cost false+3+10)
    obtain ⟨v,flagged,second⟩ := update (onBar := false) moved
      (fun _ => by simp [x,get_put]) (gas+cost false+3+9)
    obtain ⟨y,printed,path⟩ := hide_message.frame x 0
    obtain ⟨u,start,third⟩ := emitAt (pc := textpc%L.hideBar_12) flagged printed path (gas+cost false+3)
    obtain ⟨t,b,tail,last,same⟩ := page start gas
    refine ⟨t,b,((fr.trans printed).weaken (by decide)).trans tail,last,first.trans (second.trans (third.trans ?_))⟩
    rw [same]
    exact hidden _

end GWBasic.Proofs.Text.Screen
