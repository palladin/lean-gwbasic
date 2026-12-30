import GWBasic.Proofs.Text.Output
import GWBasic.Proofs.Interactive.Frame

/-! Literal messages in the text quotation. Each emitted byte is an
immediate load, a call and a RET through the device marker. -/

namespace GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic

open Core AArch64

def region : Text.Block.Region where
  cut pc := pc == textpc%L.ok || pc == textpc%L.accept
  protect _ := True

noncomputable def exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel)
    (low : Text.Block.Kept region s t := by intro i hi; rfl) :
    exec (gas+1) pc s = exec gas dst t := Text.Block.more h inside low

def Message (pc dst : Int64) (bs : List UInt8) : Prop :=
  ∀ (s : CPU.State) (gas : Nat), ∃ t, Frame s t [.X0,.X30] ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t)

theorem Message.frame {pc dst bs} (msg : Message pc dst bs) (s : CPU.State) (gas : Nat) :
    ∃ t, Frame s t [.X0,.X30] ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t) := msg s gas

theorem Message.run {pc dst bs} (msg : Message pc dst bs) {w n} {s : CPU.State}
    (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ t.get .X28 = s.get .X28 ∧
      exec (gas + 3 * bs.length) pc s = output bs (exec gas dst t) := by
  obtain ⟨t,fr,path⟩ := msg s gas
  refine ⟨t,h.keep fr.mem ?_,fr.reg _ (by decide),path⟩
  intro r hr
  apply fr.reg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide

theorem Message.done (pc : Int64) : Message pc pc [] :=
  fun _ _ => ⟨_, Frame.refl, rfl⟩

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
  have ht : Frame s t [.X0,.X30] := (Frame.refl.put (by decide)).put (by decide)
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

macro "emit_text_bytes" : tactic => `(tactic| set_option maxRecDepth 32000 in (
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

theorem crlf : Message textpc%L.newline_4 textpc%L.newline_20 [13, 10] := by emit_text_bytes

theorem ok_message : Message textpc%L.ok_16 textpc%L.ok_48 [79, 107, 13, 10] := by emit_text_bytes

theorem syntax_message : Message textpc%L.syntax_8 textpc%L.syntax_104
    "Syntax error".toUTF8.data.toList := by emit_text_bytes

end GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic
