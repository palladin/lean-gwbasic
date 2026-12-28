import GWBasic.Proofs.Interactive.Diagnostic

/-! Terminal errors before any mutation of the listing. -/

namespace GWBasic.Proofs.Interactive.Entry.Diagnostic

open GWBasic.Core GWBasic.AArch64

set_option maxRecDepth 32000
set_option maxHeartbeats 1500000

private theorem append_message {a b c xs ys} (left : Message a b xs) (right : Message b c ys) :
    Message a c (xs ++ ys) := by
  induction left with
  | done => exact right
  | byte load bl _ ih => exact .byte load bl (ih right)

variable {s : CPU.State} {n : Nat} {w : Spec.Workspace}

verify_pc L.undefinedLine .. L.undefinedLine_4
verify_pc L.undefinedLine_176

theorem undefinedLine_message : Message pc%L.undefinedLine_8 pc%L.undefinedLine_176 "Undefined line number".toUTF8.data.toList := by
  exact append_message (b := pc%L.undefinedLine_88) (xs := "Undefined ".toUTF8.data.toList) (ys := "line number".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)

theorem undefinedLine (h : Context w n s) {g : Nat} (enough : 104 ≤ g) :
    ∃ t, Stored w t ∧ exec g pc%L.undefinedLine s =
      output "Undefined line number\r\nOk\r\n".toUTF8.data.toList (.pure (.next (Model.accept [] t))) := by
  obtain ⟨gas, rfl⟩ := splitGas g 104
  obtain ⟨a, ha, start⟩ := begin_message h pc%L.undefinedLine_4 (gas + 100)
  have toMessage : exec (gas + 104) pc%L.undefinedLine s = exec (gas + 98) pc%L.undefinedLine_8 (a.put .X30 pc%L.undefinedLine_8) := by
    rw [more (step%L.undefinedLine _)]
    refine start.trans ?_
    rw [more (step%L.undefinedLine_4 _), more (step%L.device_diagnostic _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := undefinedLine_message.run (link ha pc%L.undefinedLine_8) (gas + 35)
  obtain ⟨v, stored, back⟩ := location ht gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (step%L.undefinedLine_176 _), back]
  rfl

verify_pc L.memoryError .. L.memoryError_4
verify_pc L.memoryError_112

theorem memory_message : Message pc%L.memoryError_8 pc%L.memoryError_112 "Out of memory".toUTF8.data.toList := by
  exact append_message (b := pc%L.memoryError_64) (xs := "Out of ".toUTF8.data.toList) (ys := "memory".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)

theorem memory (h : Context w n s) {g : Nat} (enough : 80 ≤ g) :
    ∃ t, Stored w t ∧ exec g pc%L.memoryError s =
      output "Out of memory\r\nOk\r\n".toUTF8.data.toList (.pure (.next (Model.accept [] t))) := by
  obtain ⟨gas, rfl⟩ := splitGas g 80
  obtain ⟨a, ha, start⟩ := begin_message h pc%L.memoryError_4 (gas + 76)
  have toMessage : exec (gas + 80) pc%L.memoryError s = exec (gas + 74) pc%L.memoryError_8 (a.put .X30 pc%L.memoryError_8) := by
    rw [more (step%L.memoryError _)]
    refine start.trans ?_
    rw [more (step%L.memoryError_4 _), more (step%L.device_diagnostic _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := memory_message.run (link ha pc%L.memoryError_8) (gas + 35)
  obtain ⟨v, stored, back⟩ := location ht gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (step%L.memoryError_112 _), back]
  rfl

end GWBasic.Proofs.Interactive.Entry.Diagnostic
