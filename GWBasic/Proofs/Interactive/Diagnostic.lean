import GWBasic.Proofs.Interactive.DiagnosticSteps
import GWBasic.Proofs.Text.Message

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s : CPU.State} {n : Nat} {w : Spec.Workspace}

namespace Extended.Diagnostic

verify_text L.startLine .. L.newline
verify_text L.newline_20 .. L.newline_24
verify_text L.syntax .. L.syntax_4
verify_text L.syntax_104 .. L.syntax_108
verify_text L.location .. L.location_4
verify_text L.endMessage .. L.endMessage
verify_text L.ok_8 .. L.ok_12
verify_text L.ok_48 .. L.ok_52
verify_text L.device_prompt .. L.device_diagnostic

end Extended.Diagnostic

both_images
namespace Diagnostic

theorem link (h : Context w n s) (a : Word) :
    Context w n (s.put .X30 a) := by
  refine h.keep rfl ?_
  intro r hr
  rw [get_put, ite_eq_right (by rintro rfl; revert hr; decide)]

theorem begin_message (h : Context w n s) (a : Int64) (gas : Nat) :
    ∃ t, Context w n t ∧
      exec (gas + 3) pc%L.startLine (s.put .X30 a.toUInt64.toBitVec) = exec gas a t := by
  let t := s.put .X30 a.toUInt64.toBitVec
  have ht := link h a.toUInt64.toBitVec
  have eq : (compared t .X13 0).equal = true := beq_iff_eq.mpr ht.column
  rw [more (step%L.startLine _), more (step%L.startLine_4 _), eq, ite_eq_right (by decide), more (step%L.startLine_8 _)]
  refine ⟨compared t .X13 0, ht.keep rfl (fun _ _ => rfl), ?_⟩
  rw [CPU.returnPC, get_compared, get_put, ite_eq_left rfl]

theorem newline (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 10) pc%L.endMessage s =
      output [13, 10] (exec gas pc%L.ok t) := by
  rw [more (step%L.endMessage _), more (step%L.newline _), get_put, ite_eq_left rfl]
  let a := (s.put .X30 pc%L.ok).put .X28 pc%L.ok
  have ha : Context w n a := by
    refine (link h pc%L.ok).keep rfl ?_
    intro r hr
    rw [show a = (s.put .X30 pc%L.ok).put .X28 pc%L.ok from rfl, get_put,
      ite_eq_right (by rintro rfl; revert hr; decide)]
  obtain ⟨u, hu, saved, emit⟩ := crlf.run ha (gas + 2)
  have reset : exec (gas + 2) pc%L.newline_20 u = exec gas pc%L.ok (u.put .X13 0) := by
    rw [more (step%L.newline_20 _), more (step%L.newline_24 _), CPU.returnPC, get_put,
      ite_eq_right (by decide), saved, show a.get .X28 = pc%L.ok by
        unfold a; rw [get_put, ite_eq_left rfl]]
    rfl
  refine ⟨u.put .X13 0, hu.keep rfl ?_, ?_⟩
  · intro r hr
    rw [get_put]
    split
    · subst r; exact hu.column.symm
    · rfl
  · change exec (gas + 2 + 3 * ([13, 10] : List UInt8).length) pc%L.newline_4 a = _
    rw [emit, reset]

/-- From the syntax handler through the final line break. The two
images diverge at the stack reload before the Ok prompt. -/
theorem diagnostic (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 56) pc%L.syntax s =
      output "Syntax error\r\n".toUTF8.data.toList (exec gas pc%L.ok t) := by
  obtain ⟨a, ha, start⟩ := begin_message h pc%L.syntax_4 (gas + 52)
  have toMessage : exec (gas + 56) pc%L.syntax s =
      exec (gas + 50) pc%L.syntax_8 (a.put .X30 pc%L.syntax_8) := by
    rw [more (step%L.syntax _)]
    refine start.trans ?_
    rw [more (step%L.syntax_4 _), more (step%L.device_diagnostic _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := syntax_message.run (link ha pc%L.syntax_8) (gas + 14)
  let v := compared t .X24 1
  let u := compared v .X24 0
  have ne : v.equal = false := by simp [v, compared, ht.direct]
  have eq : u.equal = true := beq_iff_eq.mpr ht.direct
  have work : Context w n u := ht.keep rfl (fun _ _ => rfl)
  obtain ⟨b, hb, nl⟩ := newline work gas
  refine ⟨b, hb, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (step%L.syntax_104 _), more (step%L.syntax_108 _), ne, ite_eq_left (by decide),
    more (step%L.location _), more (step%L.location_4 _), eq, ite_eq_left (by decide), nl]
  rfl

end Diagnostic
end_images

namespace Diagnostic

theorem prompt (h : Context w n s) (gas : Nat) :
    ∃ t, Stored w t ∧ exec (gas + 22) pc%L.ok s =
      output [79, 107, 13, 10] (.pure (.next (Model.accept [] t))) := by
  obtain ⟨a, ha, start⟩ := begin_message h pc%L.ok_4 (gas + 18)
  have toMessage : exec (gas + 22) pc%L.ok s = exec (gas + 16) pc%L.ok_8 (a.put .X30 pc%L.ok_8) := by
    rw [more (step%L.ok _)]
    refine start.trans ?_
    rw [more (step%L.ok_4 _), more (step%L.device_prompt _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := ok_message.run (link ha pc%L.ok_8) (gas + 4)
  have ne : (compared t .X24 2).equal = false := by simp [compared, ht.direct]
  have work : Context w n (compared t .X24 2) := ht.keep rfl (fun _ _ => rfl)
  obtain ⟨v, stored, back⟩ := accept_correct work gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (step%L.ok_40 _), more (step%L.ok_44 _), ne, ite_eq_left (by decide), back]

theorem location (h : Context w n s) (gas : Nat) :
    ∃ t, Stored w t ∧ exec (gas + 34) pc%L.location s =
      output [13, 10, 79, 107, 13, 10] (.pure (.next (Model.accept [] t))) := by
  let u := compared s .X24 0
  have eq : u.equal = true := beq_iff_eq.mpr h.direct
  have work : Context w n u := h.keep rfl (fun _ _ => rfl)
  obtain ⟨t, ht, nl⟩ := newline work (gas + 22)
  obtain ⟨v, stored, back⟩ := prompt ht gas
  refine ⟨v, stored, ?_⟩
  rw [more (step%L.location _), more (step%L.location_4 _), eq, ite_eq_left (by decide)]
  refine nl.trans ?_
  rw [back]
  rfl

theorem rejected (h : Context w n s) {g : Nat} (enough : 78 ≤ g) :
    ∃ t, Stored w t ∧ exec g pc%L.syntax s =
      output "Syntax error\r\nOk\r\n".toUTF8.data.toList (.pure (.next (Model.accept [] t))) := by
  obtain ⟨gas, rfl⟩ := splitGas g 78
  obtain ⟨a, ha, run⟩ := diagnostic h (gas + 22)
  obtain ⟨t, stored, back⟩ := prompt ha gas
  refine ⟨t, stored, ?_⟩
  rw [run, back]
  rfl

end Diagnostic

end GWBasic.Proofs.Interactive.Entry
