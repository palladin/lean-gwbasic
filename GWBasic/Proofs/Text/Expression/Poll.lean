import GWBasic.Proofs.Text.Expression.Allocate

/-! The marker call resumes inside INKEY$ for *every* device reply.
Register X0 carries the byte or status and X30 records the return PC. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC)

open ImageIndex (linked)

verify_text L.keyFunction .. L.keyFunction_12
verify_text L.keyFunction_20 .. L.keyFunction_44
verify_text L.keyFunction_56 .. L.keyFunction_56
verify_text L.inputClosed_8 .. L.inputClosed_8

def supplied (s : CPU.State) (reply : Poll) :=
  (s.put .X30 textpc%L.keyFunction_20).put .X0 (pollValue reply).toBitVec

def resumed (m : MachineState) (reply : Poll) :=
  {m with
    pc := textpc%L.keyFunction_20
    data.regs.X30 := textpc%L.keyFunction_20
    data.regs.X0 := pollValue reply}

theorem request (h : At n textpc%L.keyFunction_16 s m) (gas : Nat) :
    Console.cycle .terminal (gas+2) (.running none m) = .impure .pollKey
      (fun reply => Console.cycle .terminal gas (.running none (resumed m reply))) := by
  have pos : m.pc = textpc%L.keyFunction_16 := h.rep.state.pc
  have bl : ImageIndex.code.code[index m.pc]? = some ⟨.W64, .BL (.label "device_inkey")⟩ := by
    rw [pos,(ImageIndex.atPC textpc%L.keyFunction_16 (by decide +kernel)).1]
    rfl
  rw [Block.physical_eq,Block.physical,poll_call linked .terminal m bl]
  apply congrArg (Freer.impure Effect.pollKey)
  funext reply
  rw [Block.physical_eq]
  dsimp only [Block.physical,resumed]
  rw [pos]
  rfl

theorem supply (h : At n textpc%L.keyFunction_16 s m) (reply : Poll) :
    At n textpc%L.keyFunction_20 (supplied s reply) (resumed m reply) ∧
    Frame s (supplied s reply) [.X30,.X0] ∧ CPU.PreservesUpper m.data (resumed m reply).data := by
  have keep : CPU.PreservesUpper m.data (resumed m reply).data :=
    ⟨rfl,rfl,fun _ _ _ _ => rfl⟩
  have addr : addressOK ImageIndex.code.code.size textpc%L.keyFunction_20 :=
    by rw [ImageIndex.size];decide +kernel
  have lr := h.rep.safe.call addr
  have ok : ordinary .X0 := by decide
  have data := ((h.rep.state.data.pc s.pc).put .X30
    (textpc%L.keyFunction_20 : Int64).toUInt64.toBitVec).put .X0 (pollValue reply).toBitVec
  exact ⟨⟨⟨⟨rfl,data.pc _⟩,(lr.put ok _).atPC addr⟩,h.area.upper keep⟩,
    (Frame.refl.put (by decide)).put (by decide),keep⟩

theorem closed (h : At n textpc%L.inputClosed s m)
    (slot : Mem.loadBytes m.data.dmem 65936 8 = some ((262144 : Word).toBytes 8)) (gas : Nat) :
    Console.cycle .terminal (gas+4) (.running none m) = .pure (.done (.ok ())) := by
  let a := CPU.assign m.data .X0 262144
  have read : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.inputClosed⟩ (opcode textpc%L.inputClosed) =
      .ok ⟨a,textpc%L.inputClosed_4⟩ := by
    change Kraken.Effects.run 0 (m.data.load (.ofInt 64 ((m.data.regs.X26.toBitVec.take 64).signed + 400)) .W64
      (fun x u => .done ⟨CPU.assign u .X0 x,textpc%L.inputClosed_4⟩)) = _
    rw [h.area.base]
    unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
      Kraken.Effects.loadBytes Kraken.require_access
    erw [slot]
    dsimp only
    split <;> rfl
  obtain ⟨rep,_,one⟩ := Block.assigned (r := .X0) (v := 262144) h.rep read (gas+3)
  let d := {a with regs.SP := 262144}
  have move : Machine.cpu ImageIndex.code.labels ⟨a,textpc%L.inputClosed_4⟩ (opcode textpc%L.inputClosed_4) =
      .ok ⟨d,textpc%L.inputClosed_8⟩ := by rfl
  have two := Zero.internal (gas+2) rep move
  have bl : ImageIndex.code.code[index textpc%L.inputClosed_8]? = some ⟨.W64,.BL (.label "device_close")⟩ := by
    rw [(ImageIndex.atPC textpc%L.inputClosed_8 (by decide +kernel)).1];rfl
  obtain ⟨t,call,ret⟩ := port_call linked .terminal ⟨d,textpc%L.inputClosed_8⟩ .close bl
  rw [one,two,Block.physical_eq,Block.physical,advance,call]
  dsimp only
  rw [advance,ret]
  rfl

end GWBasic.Proofs.Text.Expression.Temps
