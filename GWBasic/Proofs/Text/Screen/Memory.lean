import GWBasic.Proofs.Text.High

/-! The text interpreter keeps the function-key bar switch at X26+432.
Zero means visible, including the zero-filled boot workspace. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {d : MachineData} {s : CPU.State} {m : MachineState} {onBar : Bool} {gas : Nat}

def flag (onBar : Bool) : Word := if onBar then 0 else 1

def setBar (d : MachineData) (onBar : Bool) := High.write d 65968 (flag onBar)

def address (onBar : Bool) : Int64 :=
  if onBar then textpc%L.keyCommand_24 else textpc%L.hideBar_8

def next (onBar : Bool) : Int64 :=
  if onBar then textpc%L.keyCommand_28 else textpc%L.hideBar_12

theorem store (base : d.regs.X26 = 65536) (slot : Zero.Mapped d 65968)
    (value : onBar = false → d.regs.X0 = 1) :
    Machine.cpu code.labels ⟨d,address onBar⟩ (opcode (address onBar)) =
      .ok ⟨setBar d onBar,next onBar⟩ := by
  cases onBar with
  | true =>
    change Kraken.Effects.run 0
      (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 432)) (w := .W64) (0 : Word)
        (fun v => .done ⟨v,textpc%L.keyCommand_28⟩)) = _
    rw [base]
    exact High.store (value := 0) slot (fun v => .done ⟨v,textpc%L.keyCommand_28⟩)
  | false =>
    change Kraken.Effects.run 0
      (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 432)) (w := .W64)
        (d.regs.X0.toBitVec.take 64) (fun v => .done ⟨v,textpc%L.hideBar_12⟩)) = _
    rw [base,value rfl]
    exact High.store (value := 1) slot (fun v => .done ⟨v,textpc%L.hideBar_12⟩)

def loaded (d : MachineData) (onBar : Bool) : MachineData :=
  {d with regs.X0 := UInt64.ofBitVec (flag onBar)}

theorem load (base : d.regs.X26 = 65536)
    (slot : Mem.loadBytes d.dmem 65968 8 = some ((flag onBar).toBytes 8)) :
    Machine.cpu code.labels ⟨d,textpc%L.clearPage_4⟩ (opcode textpc%L.clearPage_4) =
      .ok ⟨loaded d onBar,textpc%L.clearPage_8⟩ := by
  change Kraken.Effects.run 0
    (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 432)) .W64
      (fun x u => .done ⟨{u with regs.X0 := UInt64.ofBitVec x},textpc%L.clearPage_8⟩)) = _
  rw [base]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [slot]
  dsimp only
  cases onBar <;> split <;> rfl

def clearAt (onBar : Bool) : Int64 :=
  if onBar then textpc%L.clearPage_12 else textpc%L.clearWithoutBar

theorem branch (d : MachineData) (onBar : Bool) :
    Machine.cpu code.labels ⟨loaded d onBar,textpc%L.clearPage_8⟩ (opcode textpc%L.clearPage_8) =
      .ok ⟨loaded d onBar,clearAt onBar⟩ := by
  have lab : code.labels.label? "clearWithoutBar" = some textpc%L.clearWithoutBar :=
    target _ _ (by decide +kernel)
  cases onBar
  · rw [clearAt,ite_eq_right (by decide),← Kraken.Labels.label!_of_label? lab]
    rfl
  · rfl

end GWBasic.Proofs.Text.Screen
