import GWBasic.Proofs.Interactive.Diagnostic
import GWBasic.Proofs.Text.Stack

namespace GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic

open Core AArch64

variable {w : Spec.Workspace} {n : Nat} {s : CPU.State}

/-- The two additional instructions at ok reload SP. The remainder
issues Ok and calls the same editor as a blank line. -/
theorem prompt (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 20) textpc%L.ok_8 s =
      output [79, 107, 13, 10] (exec gas textpc%L.accept t) := by
  obtain ⟨a, ha, start⟩ := begin_message h textpc%L.ok_12 (gas + 16)
  have toMessage : exec (gas + 20) textpc%L.ok_8 s =
      exec (gas + 14) textpc%L.ok_16 (a.put .X30 textpc%L.ok_16) := by
    rw [more (textstep%L.ok_8 _)]
    refine start.trans ?_
    rw [more (textstep%L.ok_12 _), more (textstep%L.device_prompt _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := ok_message.run (link ha textpc%L.ok_16) (gas + 2)
  have ne : (compared t .X24 2).equal = false := by simp [compared, ht.direct]
  have work : Context w n (compared t .X24 2) := ht.keep rfl (fun _ _ => rfl)
  refine ⟨_, work, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (textstep%L.ok_48 _), more (textstep%L.ok_52 _), ne, ite_eq_left (by decide)]

end GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic

namespace GWBasic.Proofs.Text.Reader

open Core AArch64 Interactive
open Interactive.Entry (Context get_put located splitGas)
open Interactive.Entry.Extended.Diagnostic

theorem emit_message {s m pc v u gas bs left dst a sp} (r : Result s m pc v u sp)
    (endPC : region.cut dst = true) (path : exec gas pc v = output bs (exec left dst a)) :
    ∃ b, Result s m dst a b sp ∧ Console.cycle .terminal gas (.running none u) =
      output bs (Console.cycle .terminal left (.running none b)) := by
  unfold exec at path
  rw [Block.exit endPC] at path
  obtain ⟨b, rep, kept, low, eq⟩ := Block.emits r.rep path
  exact ⟨_, r.advance rep kept (fun i _ _ _ => low i trivial), eq⟩

theorem ok_prompt {s m v u w n gas sp} (work : Context w n v)
    (r : Result s m textpc%L.ok v u sp) (enough : 24 ≤ gas) :
    ∃ a b, Ready w a b ∧ Preserved s m a b ∧ Console.cycle .terminal gas (.running none u) =
      output [79, 107, 13, 10] (.pure (.next (accept [] b))) := by
  obtain ⟨left, rfl⟩ := splitGas gas 24
  obtain ⟨t, restored, step⟩ := restore_stack (gas := left + 22) r
  have work' : Context w n (v.put .X0 262144) := by
    refine work.keep rfl ?_
    intro reg hr
    rw [get_put, ite_eq_right (by rintro rfl; revert hr; decide)]
  obtain ⟨a, ctx, path⟩ := prompt work' (left + 2)
  obtain ⟨b, result, printed⟩ := emit_message restored (by decide +kernel) path
  obtain ⟨i, j, ready, mem, back⟩ := finish ctx result (by omega : 2 ≤ left + 2)
  exact ⟨i, j, ready, mem, step.trans (printed.trans (by rw [back]))⟩

/-- An oversized line number prints the full diagnostic and returns
to the prompt. No keys, break replies or poll replies are consumed. -/
theorem rejected {s m v u w n gas sp} (work : Context w n v)
    (r : Result s m textpc%L.syntax v u sp) (enough : 80 ≤ gas) :
    ∃ a b, Ready w a b ∧ Preserved s m a b ∧ Console.cycle .terminal gas (.running none u) =
      output "Syntax error\r\nOk\r\n".toUTF8.data.toList (.pure (.next (accept [] b))) := by
  obtain ⟨left, rfl⟩ := splitGas gas 80
  obtain ⟨a, ctx, path⟩ := diagnostic work (left + 24)
  obtain ⟨b, result, printed⟩ := emit_message r (by decide +kernel) path
  obtain ⟨i, j, ready, mem, back⟩ := ok_prompt ctx result (by omega : 24 ≤ left + 24)
  exact ⟨i, j, ready, mem, printed.trans (by rw [back]; rfl)⟩

end GWBasic.Proofs.Text.Reader
