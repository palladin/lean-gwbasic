import GWBasic.Proofs.Text.ScanRegion
import GWBasic.Proofs.Text.Output
import GWBasic.Proofs.Interactive.Message

namespace GWBasic.Proofs.Interactive.Entry.Scan

open Core AArch64

namespace Decimal

theorem overflow_message : Message pc%L.literalOverflow pc%L.literalOverflow_80
    "Overflow\r\n".toUTF8.data.toList := by emit_bytes

end Decimal

namespace Extended

def Message (pc dst : Int64) (bs : List UInt8) : Prop :=
  ∀ (s : CPU.State) (gas : Nat), ∃ t, Frame s t [.X0, .X30] ∧
    exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t)

theorem Message.frame {pc dst bs} (msg : Message pc dst bs) (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0, .X30] ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t) := msg s gas

theorem Message.done (pc : Int64) : Message pc pc [] :=
  fun _ _ => ⟨_, .refl, rfl⟩

theorem Message.byte {pc dst b bs}
    (load : ∀ s, Text.Block.atInstruction pc s =
      .ok (.internal, located (pc + 4) (s.put .X0 (CPU.widen b))))
    (bl : ∀ s, Text.Block.atInstruction (pc + 4) s =
      .ok (.internal, located textpc%L.device_put (s.put .X30 (pc + 8).toUInt64.toBitVec)))
    (loadOk : (region.cut pc || pc == Text.ImageIndex.pollPC) = false)
    (callOk : (region.cut (pc+4) || pc+4 == Text.ImageIndex.pollPC) = false)
    (tail : Message (pc+8) dst bs) : Message pc dst (b::bs) := by
  intro s gas
  let t := (s.put .X0 (CPU.widen b)).put .X30 (pc+8).toUInt64.toBitVec
  have ht : Frame s t [.X0, .X30] := (Frame.refl.put (by decide)).put (by decide)
  have addr : CPU.returnPC t .X30 = pc+8 := by
    rw [CPU.returnPC, show t.get .X30 = (pc+8).toUInt64.toBitVec by
      unfold t; rw [get_put, ite_eq_left rfl]]
  have char : CPU.byte (t.get .X0) = b := by simp [t, get_put, CPU.byte, CPU.widen]
  have put : exec (gas + 3 * bs.length + 1) textpc%L.device_put t =
      .impure (.writeByte b) fun _ => exec (gas + 3 * bs.length) (pc+8) t := by
    unfold exec
    rw [Text.Block.put _ _ (by decide +kernel), char, addr]
  obtain ⟨u, hu, eq⟩ := tail t gas
  refine ⟨u, ht.trans hu, ?_⟩
  rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, more (load _) loadOk, more (bl _) callOk, put, eq]
  rfl

private theorem target :
    Text.ImageIndex.code.labels.label? "device_put" = some textpc%L.device_put :=
  Text.ImageIndex.target _ _ (by decide +kernel)

macro "emit_scan_bytes" : tactic => `(tactic| set_option maxRecDepth 32000 in (
  repeat' (
    apply Message.byte
    · intro s; refine Eq.trans (Text.Block.fetch _ ?_ _) ?_ <;> first | decide | rfl
    · intro s
      refine Eq.trans (Text.Block.fetch _ ?_ _) ?_
      · decide
      exact call _ target (by decide)
    · decide +kernel
    · decide +kernel)
  exact Message.done _))

set_option maxRecDepth 32000
set_option maxHeartbeats 1500000

namespace Decimal

theorem overflow_message : Message textpc%L.literalOverflow textpc%L.literalOverflow_80
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

end Decimal

end Extended

end GWBasic.Proofs.Interactive.Entry.Scan
