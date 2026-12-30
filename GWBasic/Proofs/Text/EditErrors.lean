import GWBasic.Proofs.Text.Diagnostic

namespace GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic

open Core AArch64

variable {s : CPU.State} {n : Nat} {w : Spec.Workspace}

theorem location (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 12) textpc%L.location s =
      output [13, 10] (exec gas textpc%L.ok t) := by
  let u := compared s .X24 0
  have eq : u.equal = true := beq_iff_eq.mpr h.direct
  have work : Context w n u := h.keep rfl (fun _ _ => rfl)
  obtain ⟨t, ctx, path⟩ := newline work gas
  refine ⟨t, ctx, ?_⟩
  rw [more (textstep%L.location _), more (textstep%L.location_4 _), eq, ite_eq_left (by decide)]
  exact path

set_option maxRecDepth 32000
set_option maxHeartbeats 1500000

theorem Message.append {a b c xs ys} (left : Message a b xs) (right : Message b c ys) :
    Message a c (xs ++ ys) := by
  intro s gas
  obtain ⟨t, keep, first⟩ := left.frame s (gas + 3 * ys.length)
  obtain ⟨u, saved, last⟩ := right.frame t gas
  refine ⟨u, keep.trans saved, ?_⟩
  rw [List.length_append, Nat.mul_add, Nat.add_comm (3 * xs.length), ← Nat.add_assoc, first, last]
  exact List.foldr_append.symm

verify_text L.undefinedLine .. L.undefinedLine_4
verify_text L.undefinedLine_176 .. L.undefinedLine_176

theorem undefinedLine_message : Message textpc%L.undefinedLine_8 textpc%L.undefinedLine_176
    "Undefined line number".toUTF8.data.toList := by
  exact Message.append (b := textpc%L.undefinedLine_88)
    (xs := "Undefined ".toUTF8.data.toList) (ys := "line number".toUTF8.data.toList)
    (by emit_text_bytes) (by emit_text_bytes)

theorem undefinedLine (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 82) textpc%L.undefinedLine s =
      output "Undefined line number\r\n".toUTF8.data.toList (exec gas textpc%L.ok t) := by
  obtain ⟨a, ha, start⟩ := begin_message h textpc%L.undefinedLine_4 (gas + 78)
  have toMessage : exec (gas + 82) textpc%L.undefinedLine s =
      exec (gas + 76) textpc%L.undefinedLine_8 (a.put .X30 textpc%L.undefinedLine_8) := by
    rw [more (textstep%L.undefinedLine _)]
    refine start.trans ?_
    rw [more (textstep%L.undefinedLine_4 _), more (textstep%L.device_diagnostic _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := undefinedLine_message.run (link ha textpc%L.undefinedLine_8) (gas + 13)
  obtain ⟨v, ctx, back⟩ := location ht gas
  refine ⟨v, ctx, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (textstep%L.undefinedLine_176 _), back]
  rfl

verify_text L.memoryError .. L.memoryError_4
verify_text L.memoryError_112 .. L.memoryError_112

theorem memoryError_message : Message textpc%L.memoryError_8 textpc%L.memoryError_112
    "Out of memory".toUTF8.data.toList := by
  exact Message.append (b := textpc%L.memoryError_64)
    (xs := "Out of ".toUTF8.data.toList) (ys := "memory".toUTF8.data.toList)
    (by emit_text_bytes) (by emit_text_bytes)

theorem memoryError (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 58) textpc%L.memoryError s =
      output "Out of memory\r\n".toUTF8.data.toList (exec gas textpc%L.ok t) := by
  obtain ⟨a, ha, start⟩ := begin_message h textpc%L.memoryError_4 (gas + 54)
  have toMessage : exec (gas + 58) textpc%L.memoryError s =
      exec (gas + 52) textpc%L.memoryError_8 (a.put .X30 textpc%L.memoryError_8) := by
    rw [more (textstep%L.memoryError _)]
    refine start.trans ?_
    rw [more (textstep%L.memoryError_4 _), more (textstep%L.device_diagnostic _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := memoryError_message.run (link ha textpc%L.memoryError_8) (gas + 13)
  obtain ⟨v, ctx, back⟩ := location ht gas
  refine ⟨v, ctx, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (textstep%L.memoryError_112 _), back]
  rfl

end GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic

namespace GWBasic.Proofs.Text.Reader

open Core AArch64 Interactive
open Interactive.Entry (Context splitGas)
open Interactive.Entry.Extended.Diagnostic

theorem undefinedLine_prompt {s m v u w n gas} (work : Context w n v)
    (r : Result s m textpc%L.undefinedLine v u) (enough : 106 ≤ gas) :
    ∃ a b, Ready w a b ∧ Preserved s m a b ∧ Console.cycle .terminal gas (.running none u) =
      output "Undefined line number\r\nOk\r\n".toUTF8.data.toList (.pure (.next (accept [] b))) := by
  obtain ⟨left, rfl⟩ := splitGas gas 106
  obtain ⟨a, ctx, path⟩ := undefinedLine work (left + 24)
  obtain ⟨b, result, printed⟩ := emit_message r (by decide +kernel) path
  obtain ⟨i, j, ready, mem, back⟩ := ok_prompt ctx result (by omega : 24 ≤ left + 24)
  exact ⟨i, j, ready, mem, printed.trans (by rw [back]; rfl)⟩

theorem memoryError_prompt {s m v u w n gas} (work : Context w n v)
    (r : Result s m textpc%L.memoryError v u) (enough : 82 ≤ gas) :
    ∃ a b, Ready w a b ∧ Preserved s m a b ∧ Console.cycle .terminal gas (.running none u) =
      output "Out of memory\r\nOk\r\n".toUTF8.data.toList (.pure (.next (accept [] b))) := by
  obtain ⟨left, rfl⟩ := splitGas gas 82
  obtain ⟨a, ctx, path⟩ := memoryError work (left + 24)
  obtain ⟨b, result, printed⟩ := emit_message r (by decide +kernel) path
  obtain ⟨i, j, ready, mem, back⟩ := ok_prompt ctx result (by omega : 24 ≤ left + 24)
  exact ⟨i, j, ready, mem, printed.trans (by rw [back]; rfl)⟩

end GWBasic.Proofs.Text.Reader
