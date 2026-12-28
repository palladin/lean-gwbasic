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

verify_pc 11124 .. 11128
verify_pc 11300

theorem undefinedLine_message : Message 11132 11300 "Undefined line number".toUTF8.data.toList := by
  exact append_message (b := 11212) (xs := "Undefined ".toUTF8.data.toList) (ys := "line number".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)

theorem undefinedLine (h : Context w n s) {g : Nat} (enough : 104 ≤ g) :
    ∃ t, Stored w t ∧ exec g 11124 s =
      output "Undefined line number\r\nOk\r\n".toUTF8.data.toList (.pure (.next (Model.accept [] t))) := by
  obtain ⟨gas, rfl⟩ := splitGas g 104
  obtain ⟨a, ha, start⟩ := begin_message h 11128 (gas + 100)
  have toMessage : exec (gas + 104) 11124 s = exec (gas + 98) 11132 (a.put .X30 11132) := by
    rw [more (at11124 _)]
    refine start.trans ?_
    rw [more (at11128 _), more (at12112 _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := undefinedLine_message.run (link ha 11132) (gas + 35)
  obtain ⟨v, stored, back⟩ := location ht gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (at11300 _), back]
  rfl

verify_pc 11600 .. 11604
verify_pc 11712

theorem memory_message : Message 11608 11712 "Out of memory".toUTF8.data.toList := by
  exact append_message (b := 11664) (xs := "Out of ".toUTF8.data.toList) (ys := "memory".toUTF8.data.toList)
    (by emit_bytes) (by emit_bytes)

theorem memory (h : Context w n s) {g : Nat} (enough : 80 ≤ g) :
    ∃ t, Stored w t ∧ exec g 11600 s =
      output "Out of memory\r\nOk\r\n".toUTF8.data.toList (.pure (.next (Model.accept [] t))) := by
  obtain ⟨gas, rfl⟩ := splitGas g 80
  obtain ⟨a, ha, start⟩ := begin_message h 11604 (gas + 76)
  have toMessage : exec (gas + 80) 11600 s = exec (gas + 74) 11608 (a.put .X30 11608) := by
    rw [more (at11600 _)]
    refine start.trans ?_
    rw [more (at11604 _), more (at12112 _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := memory_message.run (link ha 11608) (gas + 35)
  obtain ⟨v, stored, back⟩ := location ht gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (at11712 _), back]
  rfl

end GWBasic.Proofs.Interactive.Entry.Diagnostic
