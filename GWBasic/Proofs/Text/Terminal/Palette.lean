import GWBasic.Proofs.Text.Terminal.Digits

/-! The assembly reverses the outer two bits of a BASIC color index when selecting the ANSI color. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)
open Spec.Text (colorCode)
variable {fg bg : Option Nat} {base : Nat}


verify_text L.colorCommand .. L.colorCommand_20
verify_text L.colorCommand_64 .. L.colorCommand_64
verify_text L.foreground .. L.background_12
verify_text L.background_32 .. L.palette_20
verify_text L.palette_28 .. L.palette_28

theorem steady : Message textpc%L.colorCommand_24 textpc%L.colorCommand_64 (encoded "\x1b[25;") := by
  emit_text_bytes
theorem blinking : Message textpc%L.blinking textpc%L.foreground (encoded "\x1b[5;") := by
  emit_text_bytes
theorem startBG : Message textpc%L.background_16 textpc%L.background_32 (encoded "\x1b[") := by
  emit_text_bytes
theorem paletteEnd : Message textpc%L.palette_32 textpc%L.palette_40 (encoded "m") := by
  emit_text_bytes

def colorBase (n : Nat) := if n % 16 < 8 then 30 else 90

def bits (x : Word) := ((x &&& 1) <<< 2) + (x &&& 2) + ((x &&& 4) >>> 2)

private theorem values : ∀ i : Fin 32,
    bits (.ofNat 64 i.val) = .ofNat 64 (colorCode i.val) ∧ colorCode i.val ≤ 7 ∧
    ((BitVec.ofNat 64 i.val &&& 8) == 0) = decide (i.val % 16 < 8) := by
  decide +kernel

theorem paletteValue (small : i < 32) :
    bits (.ofNat 64 i) = .ofNat 64 (colorCode i) ∧ colorCode i ≤ 7 ∧
    ((BitVec.ofNat 64 i &&& 8) == 0) = decide (i % 16 < 8) := values ⟨i,small⟩

theorem addBlue (d : MachineData) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.palette_24⟩ (opcode textpc%L.palette_24) =
      .ok ⟨CPU.assign d .X16 (CPU.val d .X16 + (CPU.val d .X0 >>> 2)),textpc%L.palette_28⟩ := by
  change @Except.ok String MachineState ⟨CPU.assign d .X16
    ((CPU.val d .X16).take 64 + ((CPU.val d .X0).take 64 >>> 2)),textpc%L.palette_28⟩ = _
  simp [BitVec.take]

theorem paletteReturn (h : Ending w env shadow r loc lines last xs textpc%L.palette_40 s m)
    (link : CPU.returnPC s .X8 = dst) (gas : Nat) (ok : addressOK codeSize dst) :
    ∃ b, Ending w env shadow r loc lines last xs dst s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.active.here.rep
  have data : CPU.DataRep s m.data := rep.state.data.pc s.pc
  have step : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.palette_40⟩ (opcode textpc%L.palette_40) =
      .ok ⟨m.data,dst⟩ := by
    change @Except.ok String MachineState ⟨m.data, Int64.ofInt ((CPU.val m.data .X8).take 64).signed⟩ = _
    rw [data.values,←link]
    simp [BitVec.take, BitVec.signed, CPU.returnPC]
    rfl
  have after := Zero.represents rep data rfl ok
  have fr : Frame s s [] := .refl
  exact ⟨_,h.move fr (h.active.keep fr (h.active.toLive.move fr after (.refl _))),
    Zero.internal gas rep step⟩

end GWBasic.Proofs.Text.Terminal
