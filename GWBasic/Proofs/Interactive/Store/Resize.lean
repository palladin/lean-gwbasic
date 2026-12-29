import GWBasic.Proofs.Interactive.Store.Commit
import GWBasic.Proofs.Interactive.Store.Errors

/-! The capacity test precedes all writes. An error leaves the program,
current line and typed scalar environment unchanged. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)
open Scan (Staged)

verify_pc L.resize .. L.resize_20

inductive Outcome (w : Spec.Workspace) : Except Spec.Diagnostic Spec.Workspace → Cycle Model.State → Prop
  | ok {w' t} (stored : Stored w' t) : Outcome w (.ok w') (.pure (.next (Model.accept [] t)))
  | error {d t} (stored : Stored w t) : Outcome w (.error d)
      (output (d.text ++ "\r\nOk\r\n").toUTF8.data.toList (.pure (.next (Model.accept [] t))))

def resized (pre post : List Line) (l : Line) : Except Spec.Diagnostic Spec.Workspace :=
  if (records (updated pre post l)).length > 60300 then .error .memory
  else .ok {lines := updated pre post l, current := l.number}

variable {s t : CPU.State} {i gas n : Nat} {pre post : List Line} {l : Line}
  {w : Spec.Workspace} {rs : List XReg} {out : List UInt8}

theorem keepStage (h : Staged w n out s) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X9, .X11, .X24, .X13, .X7, .X3], r ∉ rs := by decide) :
    Staged w n out t := by
  refine ⟨h.toContext.keep fr.mem ?_, h.size, h.buffer.same fr.mem,
    (fr.reg _ (keep _ (by decide))).trans h.finish⟩
  intro r hr
  apply fr.reg _ (keep _ _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp

structure Target (w : Spec.Workspace) (pre post : List Line) (l : Line) (i : Nat)
    (s : CPU.State) : Prop extends Staged w l.number (body l) s where
  old : i + (records post).length ≤ 61324
  start_le : start pre ≤ i
  dest : s.get .X10 = .ofNat 64 (start pre)
  len : s.get .X6 = .ofNat 64 (added l).length
  src : s.get .X2 = .ofNat 64 i
  endPtr : s.get .X11 = .ofNat 64 (i + (records post).length)
  front : bytesAt s 1024 (records pre)
  tail : bytesAt s i (records post)

abbrev resizeRegs : List XReg := [.X0, .X8, .X15]

private theorem compute (h : Target w pre post l i s) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.resize s =
        exec gas (if (records (updated pre post l)).length > 60300 then pc%L.memoryError else pc%L.resize_24) t ∧
      Frame s t resizeRegs ∧ t.get .X15 = .ofNat 64 (start pre + (added l).length) ∧
      t.get .X8 = .ofNat 64 (start (updated pre post l)) := by
  have stop : start (updated pre post l) = (records post).length + (start pre + (added l).length) := by
    unfold start
    rw [update_length]
    omega
  have sub : BitVec.ofNat 64 (i + (records post).length) - .ofNat 64 i =
      BitVec.ofNat 64 (records post).length := by
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 i = x
    generalize BitVec.ofNat 64 (records post).length = y
    bv_decide
  have setup : ∃ t, exec (gas+6) pc%L.resize s = exec (gas+2) pc%L.resize_16 t ∧ Frame s t resizeRegs ∧
      t.get .X15 = .ofNat 64 (start pre + (added l).length) ∧
      t.get .X8 = .ofNat 64 (start (updated pre post l)) ∧ t.get .X0 = 61325 := by
    execute_pc L.resize .. L.resize_12
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp [-List.length_flatMap, get_put, h.dest, h.len, h.src, h.endPtr, sub, stop, ← BitVec.ofNat_add]
  obtain ⟨a, run, fr, dst, last, limit⟩ := setup
  have size := h.size
  change (body l).length ≤ 2295 at size
  have bound : start (updated pre post l) < 2^64 := by
    rw [stop, added_length]
    have := h.old
    have := h.start_le
    split <;> omega
  have cmp : decide (a.get .X0 ≤ a.get .X8) = true ↔ (records (updated pre post l)).length > 60300 := by
    rw [decide_eq_true_eq, last, limit, show (61325 : Word) = .ofNat 64 61325 from rfl,
      ofNat_ge (by decide) bound, start]
    omega
  refine ⟨compared a .X8 (a.get .X0), ?_, fr.cmp, dst, last⟩
  rw [run, more (step%L.resize_16 _), BitVec.shiftLeft_zero, more (step%L.resize_20 _), compared_ge]
  simp only [cmp]

theorem resize (h : Target w pre post l i s) (small : l.number ≤ 65529)
    (budget : 21006 + 8*(records post).length ≤ gas) :
    Outcome w (resized pre post l) (exec gas pc%L.resize s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 6
  obtain ⟨t, run, fr, dst, last⟩ := compute h k
  have staged := keepStage h.toStaged fr
  rw [run, resized]
  split
  · obtain ⟨v, work, back⟩ := Diagnostic.memory staged.toContext (g := k) (by omega)
    rw [back]
    exact .error work
  · rename_i fits
    have layout : Layout pre post l i t := ⟨staged.stored.idle, h.old, by omega, staged.number, staged.direct,
      staged.column, (fr.reg _ (by decide)).trans h.dest, (fr.reg _ (by decide)).trans h.len,
      (fr.reg _ (by decide)).trans h.src, dst, (fr.reg _ (by decide)).trans h.endPtr,
      last, h.front.same fr.mem, h.tail.same fr.mem, staged.size, staged.buffer, staged.finish⟩
    obtain ⟨v, work, back⟩ := commit layout small (gas := k) (by omega)
    rw [back]
    exact .ok work

end GWBasic.Proofs.Interactive.Entry.Store
