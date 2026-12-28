import GWBasic.Proofs.AArch64.Semantics

namespace GWBasic.AArch64

open Machine CPU

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- Every instruction admitted by the loader has a proved CPU rule. -/
theorem CPU.rule_supported {L : Kraken.Labels} {n i : Nat} {ins : Kraken.AArch64.Instr}
    (h : admissible L n i ins) : (rule L n i ins).isSome := by
  unfold admissible at h
  split at h <;> try contradiction
  all_goals simp only [decide_eq_true_eq, Bool.and_eq_true, targetOK] at h
  all_goals dsimp only [rule]
  -- Most operations use exactly the loader's guard. MOV can also save
  -- the link register, and branches must first resolve their labels.
  all_goals first
    | solve
      | simp only [writeReg, cmp, address, loadByte, storeByte, ret, dite_eq_left h,
          Option.isSome_some] <;> rfl
    | solve
      | simp only [move, dite_eq_left h.1]
        split
        · rfl
        · rename_i noSave
          have dest := h.2.2.resolve_left (fun save => noSave ⟨h.2.1, save⟩)
          simp only [writeReg, dite_eq_left (And.intro h.2.1 dest)]
          rfl
    | simp only [jump, call, branch]
      split
      · rename_i eq
        simp [eq] at h
      · rename_i eq
        simp [eq] at h
        rw [dite_eq_left h]
        rfl

theorem Checked.bounds (g : Checked) : 2 ≤ g.image.code.size ∧ g.image.code.size < 65536 := by
  have ok := g.valid
  rw [AArch64.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1

theorem Checked.fetch (g : Checked) {s : State} (h : Safe g.image.code.size s) :
    ∃ ins, g.image.code[index s.pc]? = some ins ∧ supported g.image (index s.pc) ins := by
  have pos := h.pc
  simp only [addressOK, decide_eq_true_eq] at pos
  have ok := g.valid
  rw [AArch64.valid, Bool.and_eq_true, List.all_eq_true] at ok
  have bound : index s.pc < g.image.code.size := by rw [index]; omega
  have eq := Array.getElem?_eq_getElem bound
  refine ⟨_, eq, ok.2 (_, index s.pc) ?_⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simp [eq]

theorem Checked.start (g : Checked) : addressOK g.image.code.size 0 := by
  have := g.bounds
  simp [addressOK]; omega

theorem Checked.interrupt (g : Checked) : addressOK g.image.code.size (offset 1) := by
  have := g.bounds
  rw [addressOK, decide_eq_true_eq]
  change 0 ≤ (4 : Int) ∧ 4 < 4 * (g.image.code.size : Int) ∧ 4 % 4 = 0
  omega

theorem Checked.initial (g : Checked) : Safe g.image.code.size {} := by
  refine ⟨g.start, ?_, ?_, by simp [State.get], by simp [State.get, mask]⟩ <;>
    simpa [returnPC, State.get] using! g.start

theorem CPU.Safe.submit (g : Checked) {s : State} (h : Safe g.image.code.size s) (line : List UInt8) :
    Safe g.image.code.size (CPU.submit s line) := by
  have go (xs : List (UInt8 × Nat)) (w : State) (hw : Safe g.image.code.size w) :
      Safe g.image.code.size (xs.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) w) := by
    induction xs generalizing w with
    | nil => exact hw
    | cons p ps ih => exact ih _ ⟨hw.pc, hw.lr, hw.link, hw.base, hw.scratch⟩
  exact go _ _ (h.atPC g.start)

end GWBasic.AArch64
