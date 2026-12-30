import GWBasic.Proofs.Interactive.Store.Resize

/-! At the edit entry, X6 is the size of the replacement record, or
zero for deletion. Locate the old record without changing the workspace. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)
open Scan (Staged Ready)

verify_pc L.edit .. L.locateEdit_12

variable {s : CPU.State} {gas reserve : Nat} {pre post : List Line} {l : Line} {w : Spec.Workspace}

private theorem length (h : Ready w l.number (body l) s) (src : Source l.body) (gas : Nat) :
    ∃ g a, gas ≤ g ∧ a.mem = s.mem ∧ exec (gas+5) pc%L.edit s = exec g pc%L.locateEdit a ∧
      Staged w l.number (body l) a ∧ a.get .X6 = .ofNat 64 (added l).length := by
  let t := compared ((s.put .X0 61437).put .X6 (s.get .X3 - 61437)) .X1 0
  have fr : Frame s t [.X0, .X6] := by unfold t; keep_registers
  have eq : t.equal = true ↔ emptyLine l := by
    change (t.get .X1 == 0) = true ↔ _
    rw [beq_iff_eq, fr.reg _ (by decide), h.first]
    exact first_zero (source_ok src)
  have run : exec (gas+5) pc%L.edit s = exec (gas+1) (if !t.equal then pc%L.locateEdit else pc%L.edit_16) t := by
    store_pc L.edit .. L.edit_12
    simp [t, get_put]
  rw [run, added_length]
  by_cases erase : emptyLine l
  · rw [ite_eq_right (by simp [eq.mpr erase]), more (step%L.edit_16 _), ite_eq_left erase]
    exact ⟨gas, t.put .X6 0, Nat.le_refl _, rfl, rfl, keepStage h.toStaged (fr.put (by decide)),
      by rw [get_put, ite_eq_left rfl]; rfl⟩
  · rw [ite_eq_left (by simp [← Bool.not_eq_true, eq, erase]), ite_eq_right erase]
    refine ⟨gas+1, t, Nat.le_succ _, rfl, rfl, keepStage h.toStaged fr, ?_⟩
    rw [show t = compared _ _ _ from rfl, get_compared, get_put, ite_eq_left rfl,
      h.finish, BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (body l).length = x
    bv_decide

private theorem found (ok : Listing post) (small : l.number ≤ 65529)
    (h : Staged w l.number (body l) s) (len : s.get .X6 = .ofNat 64 (added l).length)
    (pos : s.get .X10 = .ofNat 64 (start pre)) (value : s.get .X5 = .ofNat 64 (first post))
    (parts : w.lines = pre ++ post) (gas : Nat) :
    ∃ t, t.mem = s.mem ∧ exec (gas+3) pc%L.locateEdit_4 s = exec gas (if l.number = first post then pc%L.locateEdit_16 else pc%L.insert) t ∧
      Target w pre post l (start pre) t := by
  let t := compared (s.put .X2 (s.get .X10)) .X7 (s.get .X5)
  have fr : Frame s t [.X2] := by unfold t; keep_registers
  have test : t.equal = true ↔ l.number = first post := by
    have le : first post ≤ 65535 := by
      cases post with
      | nil => exact Nat.le_refl _
      | cons old rest =>
        have := ok.number old (by simp)
        exact Nat.le_trans this (by decide)
    change (t.get .X7 == s.get .X5) = true ↔ _
    rw [beq_iff_eq, fr.reg _ (by decide), h.number, value, ofNat_eq (by omega) (by omega)]
  have split : records w.lines = records pre ++ records post := by
    rw [parts]; exact List.flatMap_append
  have le := h.stored.capacity
  rw [← program_size, show w.lines.flatMap record = _ from split, List.length_append] at le
  have bytes := h.stored.listing
  rw [show w.lines.flatMap record = _ from split, bytesAt.append] at bytes
  refine ⟨t, fr.mem, ?_, keepStage h fr, by unfold start; omega, Nat.le_refl _,
    (fr.reg _ (by decide)).trans pos, (fr.reg _ (by decide)).trans len, ?_, ?_,
    bytes.1.same fr.mem, bytes.2.same fr.mem⟩
  · store_pc L.locateEdit_4 .. L.locateEdit_12
    rw [get_put, ite_eq_right (by decide : XReg.X2 ≠ .X5), BitVec.shiftLeft_zero]
    change exec _ (if !t.equal then pc%L.insert else pc%L.locateEdit_16) t = _
    by_cases hit : l.number = first post
    · rw [ite_eq_right (by simp [test.mpr hit]), ite_eq_left hit]
    · rw [ite_eq_left (by simp [← Bool.not_eq_true, test, hit]), ite_eq_right hit]
  · simp [t, get_compared, get_put, pos]
  · rw [fr.reg _ (by decide), h.limit, ← program_size, show w.lines.flatMap record = _ from split,
      List.length_append, start, Nat.add_assoc]

abbrev left (w : Spec.Workspace) (l : Line) := before w.lines l.number
abbrev right (w : Spec.Workspace) (l : Line) := after w.lines l.number

theorem locate (ok : Listing w.lines) (small : l.number ≤ 65529) (src : Source l.body)
    (h : Ready w l.number (body l) s)
    (budget : reserve + 21 + 11 * (records (left w l)).length ≤ gas) :
    ∃ g t, reserve ≤ g ∧ t.mem = s.mem ∧ exec gas pc%L.edit s =
        exec g (if l.number = first (right w l) then pc%L.locateEdit_16 else pc%L.insert) t ∧
      Target w (left w l) (right w l) l (start (left w l)) t := by
  unfold left at budget
  obtain ⟨k, rfl⟩ := splitGas gas 5
  obtain ⟨u, a, lo, init, run, stage, len⟩ := length h src k
  obtain ⟨m, rfl⟩ := splitGas u 1
  let b := a.put .X30 pc%L.locateEdit_4
  have fr : Frame a b [.X30] := Frame.refl.put (by decide)
  have cap := stage.stored.capacity
  rw [← program_size] at cap
  have limit := stage.limit
  rw [← program_size] at limit
  obtain ⟨p, q, spare, search, kept, ptr, firstNum⟩ := findLine (s := b) (n := l.number) m
    (reserve+3) ok (by omega) (by omega) cap ((fr.reg _ (by decide)).trans limit)
    ((fr.reg _ (by decide)).trans stage.number) (stage.stored.listing.same fr.mem)
  rw [show CPU.returnPC b .X30 = pc%L.locateEdit_4 by unfold b CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl] at search
  obtain ⟨g, rfl⟩ := splitGas p 3
  obtain ⟨t, read, step, target⟩ := found (ok.sub (List.dropWhile_subset _)) small
    (keepStage (keepStage stage fr) kept)
    ((kept.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans len))
    ptr firstNum (split_lines _ _).symm g
  exact ⟨g, t, by omega, read.trans (kept.mem.trans (fr.mem.trans init)), run.trans ((more (step%L.locateEdit _)).trans (search.trans step)), target⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Store
