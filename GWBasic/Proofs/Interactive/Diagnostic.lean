import GWBasic.Proofs.Interactive.DiagnosticSteps
import GWBasic.Proofs.Interactive.Classify

namespace GWBasic.Proofs.Interactive.Entry.Diagnostic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s : CPU.State} {n : Nat} {w : Spec.Workspace}

theorem link (h : Context w n s) (a : Word) :
    Context w n (s.put .X30 a) := by
  refine h.keep rfl ?_
  intro r hr
  rw [get_put, ite_eq_right (by rintro rfl; revert hr; decide)]

theorem begin_message (h : Context w n s) (a : Int64) (gas : Nat) :
    ∃ t, Context w n t ∧
      exec (gas + 3) 7196 (s.put .X30 a.toUInt64.toBitVec) = exec gas a t := by
  let t := s.put .X30 a.toUInt64.toBitVec
  have ht := link h a.toUInt64.toBitVec
  have eq : (compared t .X13 0).equal = true := beq_iff_eq.mpr ht.column
  rw [more (at7196 _), more (at7200 _), eq, ite_eq_right (by decide), more (at7204 _)]
  refine ⟨compared t .X13 0, ht.keep rfl (fun _ _ => rfl), ?_⟩
  rw [CPU.returnPC, get_compared, get_put, ite_eq_left rfl]

private theorem newline (h : Context w n s) (gas : Nat) :
    ∃ t, Context w n t ∧ exec (gas + 10) 12016 s =
      output [13, 10] (exec gas 12020 t) := by
  rw [more (at12016 _), more (at7208 _), get_put, ite_eq_left rfl]
  let a := (s.put .X30 12020).put .X28 12020
  have ha : Context w n a := by
    refine (link h 12020).keep rfl ?_
    intro r hr
    rw [show a = (s.put .X30 12020).put .X28 12020 from rfl, get_put,
      ite_eq_right (by rintro rfl; revert hr; decide)]
  obtain ⟨u, hu, saved, emit⟩ := crlf.run ha (gas + 2)
  have reset : exec (gas + 2) 7228 u = exec gas 12020 (u.put .X13 0) := by
    rw [more (at7228 _), more (at7232 _), CPU.returnPC, get_put,
      ite_eq_right (by decide), saved, show a.get .X28 = 12020 by
        unfold a; rw [get_put, ite_eq_left rfl]]
    rfl
  refine ⟨u.put .X13 0, hu.keep rfl ?_, ?_⟩
  · intro r hr
    rw [get_put]
    split
    · subst r; exact hu.column.symm
    · rfl
  · change exec (gas + 2 + 3 * ([13, 10] : List UInt8).length) 7212 a = _
    rw [emit, reset]

theorem prompt (h : Context w n s) (gas : Nat) :
    ∃ t, Stored w t ∧ exec (gas + 22) 12020 s =
      output [79, 107, 13, 10] (.pure (.next (Model.accept [] t))) := by
  obtain ⟨a, ha, start⟩ := begin_message h 12024 (gas + 18)
  have toMessage : exec (gas + 22) 12020 s = exec (gas + 16) 12028 (a.put .X30 12028) := by
    rw [more (at12020 _)]
    refine start.trans ?_
    rw [more (at12024 _), more (at12108 _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := ok_message.run (link ha 12028) (gas + 4)
  have ne : (compared t .X24 2).equal = false := by simp [compared, ht.direct]
  have work : Context w n (compared t .X24 2) := ht.keep rfl (fun _ _ => rfl)
  obtain ⟨v, stored, back⟩ := accept_correct work gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [more (at12060 _), more (at12064 _), ne, ite_eq_left (by decide), back]

theorem location (h : Context w n s) (gas : Nat) :
    ∃ t, Stored w t ∧ exec (gas + 34) 11968 s =
      output [13, 10, 79, 107, 13, 10] (.pure (.next (Model.accept [] t))) := by
  let u := compared s .X24 0
  have eq : u.equal = true := beq_iff_eq.mpr h.direct
  have work : Context w n u := h.keep rfl (fun _ _ => rfl)
  obtain ⟨t, ht, nl⟩ := newline work (gas + 22)
  obtain ⟨v, stored, back⟩ := prompt ht gas
  refine ⟨v, stored, ?_⟩
  rw [more (at11968 _), more (at11972 _), eq, ite_eq_left (by decide)]
  refine nl.trans ?_
  rw [back]
  rfl

private theorem syntax_tail (h : Context w n s) (gas : Nat) :
    ∃ t, Stored w t ∧ exec (gas + 36) 10976 s =
      output [13, 10, 79, 107, 13, 10] (.pure (.next (Model.accept [] t))) := by
  let a := compared s .X24 1
  have ne : a.equal = false := by simp [a, compared, h.direct]
  rw [more (at10976 _), more (at10980 _), ne, ite_eq_left (by decide)]
  exact location (s := a) (h.keep rfl (fun _ _ => rfl)) gas

theorem rejected (h : Context w n s) {g : Nat} (enough : 78 ≤ g) :
    ∃ t, Stored w t ∧ exec g 10872 s =
      output "Syntax error\r\nOk\r\n".toUTF8.data.toList (.pure (.next (Model.accept [] t))) := by
  obtain ⟨gas, rfl⟩ := splitGas g 78
  obtain ⟨a, ha, start⟩ := begin_message h 10876 (gas + 74)
  have toMessage : exec (gas + 78) 10872 s = exec (gas + 72) 10880 (a.put .X30 10880) := by
    rw [more (at10872 _)]
    refine start.trans ?_
    rw [more (at10876 _), more (at12112 _), CPU.returnPC, get_put, ite_eq_left rfl]
    rfl
  obtain ⟨t, ht, _, emit⟩ := syntax_message.run (link ha 10880) (gas + 36)
  obtain ⟨v, stored, back⟩ := syntax_tail ht gas
  refine ⟨v, stored, ?_⟩
  rw [toMessage]
  refine emit.trans ?_
  rw [back]
  rfl

end GWBasic.Proofs.Interactive.Entry.Diagnostic
