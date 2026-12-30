import GWBasic.Proofs.Text.Reader

namespace GWBasic.Proofs.Text.Reader

open Core AArch64 Interactive
open Interactive.Entry (Context get_put located transfer)
open Kraken.AArch64 (MachineState)

verify_text L.accept .. L.accept
verify_text L.device_accept .. L.device_accept

theorem Result.advance {s m pc v u dst a b sp} (r : Result s m pc v u sp)
    (rep : Block.Represents (located dst a) b)
    (upper : CPU.PreservesUpper u.data b.data)
    (low : ∀ i, 256 ≤ i → i < 65536 → i ≠ 877 →
      a.read (.ofNat 64 i) = v.read (.ofNat 64 i)) :
    Result s m dst a b sp := by
  refine ⟨rep, upper.base.trans r.base, upper.stack.trans r.stack, ?_,
    r.memory.trans ⟨low, fun p n lo hi _ => upper.memory p n lo hi⟩⟩
  rw [upper.memory _ _ (by decide) (by decide), r.slot]

/-- At the accept call the physical BL and RET resume the editor, with
the return address in X30 and the program and environment unchanged. -/
theorem finishStored {w s m v u gas} (work : Stored w v)
    (limit : v.get .X11 = .ofNat 64 (1024 + Spec.used w.lines))
    (r : Result s m textpc%L.accept v u) (enough : 2 ≤ gas) :
    ∃ a b, Ready w a b ∧ Preserved s m a b ∧ a.mem = v.mem ∧ CPU.PreservesUpper u.data b.data ∧
      Console.cycle .terminal gas (.running none u) = .pure (.next (accept [] b)) := by
  obtain ⟨left, rfl⟩ := Interactive.Entry.splitGas gas 2
  obtain ⟨t, call, next, saved⟩ := Block.single r.rep
    (by change (textpc%L.accept : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.accept v)
  obtain ⟨b, ret, rep, kept⟩ := Block.single next
    (by change (textpc%L.device_accept : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.device_accept _)
  have after := r.advance rep (saved.trans kept) (fun _ _ _ _ => rfl)
  refine ⟨_, b, ⟨?_, rep, after.base, after.stack, ⟨_, after.slot⟩⟩,
    ⟨after.memory.low, after.memory.high⟩, rfl, saved.trans kept, ?_⟩
  · refine transfer work rfl ?_ ?_
    · change (v.put .X30 textpc%L.accept_4).get .X9 = _
      simp [get_put]
    · change (v.put .X30 textpc%L.accept_4).get .X11 = _
      simp [get_put, limit]
  · rw [Block.physical_eq, Block.physical, advance, call]
    dsimp only
    rw [advance, ret]
    rfl

theorem finish {w n s m v u gas} (work : Context w n v)
    (r : Result s m textpc%L.accept v u) (enough : 2 ≤ gas) :
    ∃ a b, Ready w a b ∧ Preserved s m a b ∧
      Console.cycle .terminal gas (.running none u) = .pure (.next (accept [] b)) := by
  obtain ⟨a, b, ready, kept, _, _, path⟩ := finishStored work.stored work.limit r enough
  exact ⟨a, b, ready, kept, path⟩

theorem empty_editor :
    Keyboard.Represents ⟨.editing, []⟩ (seedEditor []) :=
  ⟨Keyboard.editingPC_eq, Nat.zero_le _, rfl, Keyboard.Buffer.prefill (Nat.zero_le _)⟩

end GWBasic.Proofs.Text.Reader
