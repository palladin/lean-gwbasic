import GWBasic.Proofs.Interactive.GoSpaces

namespace GWBasic.Proofs.Interactive.Entry.Scan.Names.Go

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars tokens)

verify_decision expectT 2552 .. 2576
verify_decision expectO 2592 .. 2616
verify_decision boundary 2644 .. 2700

variable {w : Spec.Workspace} {n i k gas : Nat} {xs out rest : List UInt8}
  {target : Bool} {s : CPU.State}

theorem Probe.test {d : Decision} (code : d.Valid)
    (h : Probe w n i xs out target k rest s)
    (val : s.get .X1 = CPU.widen (rest.headD 0)) {pc : Int64}
    (which : ∀ y, (d.eval (CPU.widen (rest.headD 0)) y).1 = pc)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Probe w n i xs out target k rest t ∧
      exec (gas + d.cost) d.pc s = exec g pc t := by
  obtain ⟨g, t, enough, mem, keep, _, run⟩ :=
    code.run s (gas + d.cost) gas (Nat.le_refl _)
  rw [val, which] at run
  refine ⟨g, t, enough, h.keep (h.toTape.keep mem ?_) mem
    (keep _ (by decide)) (keep _ (by decide)), run⟩
  intro r hr
  apply keep
  rintro rfl
  revert hr
  decide

theorem toT (b : UInt8) (v : Word) : (expectT.eval (CPU.widen b) v).1 =
    if upper b = 84 then 2580 else 296 := by
  have check : ∀ b : UInt8, (expectT.eval (CPU.widen b) 0).1 =
      if upper b = 84 then 2580 else 296 := by decide +kernel
  exact check b

theorem toO (b : UInt8) (v : Word) : (expectO.eval (CPU.widen b) v).1 =
    if upper b = 79 then 2620 else 296 := by
  have check : ∀ b : UInt8, (expectO.eval (CPU.widen b) 0).1 =
      if upper b = 79 then 2620 else 296 := by decide +kernel
  exact check b

private theorem follows (b : UInt8) (v : Word) : (boundary.eval (CPU.widen b) v).1 =
    if nameChar b then 296 else 2704 := by
  have check : ∀ b : UInt8, (boundary.eval (CPU.widen b) 0).1 =
      if nameChar b then 296 else 2704 := by decide +kernel
  exact check b

def Result (w : Spec.Workspace) (n : Nat) (xs out : List UInt8) (target : Bool)
    (reserve : Nat) (run : Cycle Model.State) : Option (List UInt8) → Prop
  | none => Reached w n xs (raw out) target 296 (reserve + allowance xs) run
  | some tail => Reached w n tail (out ++ [137]) true 296 (reserve + allowance tail) run

theorem Probe.accept (h : Probe w n i xs out target k rest s) (gas : Nat) :
    Reached w n rest (out ++ [137]) true 296 gas (exec (gas + 7) 2704 s) := by
  let t := s.put .X2 (s.get .X20)
  have size := h.len
  have bound := h.bound
  have space := h.space
  have ready : Tape w n (i+k) rest (out ++ [71,79]) target t := by
    refine ⟨h.toContext.keep rfl ?_,
      ⟨by omega, fun b hb => h.legal.printable b (h.suffix.subset hb)⟩,
      by omega, ?_, h.ahead, h.staged, ?_, ?_, ?_⟩
    · intro r hr
      have ne : XReg.X2 ≠ r := fun eq => by subst r; revert hr; decide
      unfold t; rw [get_put, ite_eq_right ne]
    · unfold raw at space; omega
    · rw [show t = s.put .X2 _ from rfl, get_put, ite_eq_left rfl, h.cursor]
    · unfold t; rw [get_put, ite_eq_right (by decide)]; exact h.dest
    · simp [t, get_put, h.flag]
  have start : t.get .X14 = .ofNat 64 (61440 + out.length) := by
    simp [t, get_put, h.start]
  have write : Substitute 2708 292 137 := by
    intro g u
    rw [Entry.more (at2708 _), Entry.more (at2712 _), Entry.more (at2716 _), Entry.more (at2720 _), Entry.more (at2724 _)]
    simp [substituted, CPU.widen, get_put, get_write]
    rfl
  rw [Entry.more (at2704 _), write, Entry.more (at292 _)]
  exact ⟨_, gas, _, (substitute ready start (by decide) 137).setMode true, Nat.le_refl _, rfl⟩

private theorem width (h : Probe w n i xs out target k rest s) (gas : Nat) :
    ∃ t, Probe w n i xs out target k rest t ∧
      exec (gas + 3) 2624 s = exec gas (if 4 ≤ k then 2704 else 2636) t := by
  let u := s.put .X6 (.ofNat 64 k)
  let t := compared u .X6 4
  have kept : Probe w n i xs out target k rest t := by
    refine h.keep ((h.toTape.put .X6 _).cmp .X6 _) rfl ?_ ?_ <;> simp [t, u, get_compared, get_put]
  have test : t.ge = true ↔ 4 ≤ k := by
    have := h.len
    have bound := h.bound
    unfold capacity at bound
    change decide ((4 : Word) ≤ u.get .X6) = true ↔ _
    unfold u
    rw [decide_eq_true_eq, get_put, ite_eq_left rfl, BitVec.le_def, BitVec.toNat_ofNat]
    change 4 ≤ k % 2^64 ↔ _
    omega
  refine ⟨t, kept, ?_⟩
  rw [more (at2624 _), BitVec.shiftLeft_zero, h.cursor, h.source,
    BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, more (at2628 _), more (at2632 _)]
  change exec gas (if t.ge then 2704 else 2636) t = _
  simp only [test]

theorem checkBoundary (h : Probe w n i xs out target k rest s)
    {reserve : Nat} (enough : reserve + allowance xs + 27 ≤ gas) :
    Result w n xs out target reserve (exec gas 2624 s)
      (if 4 ≤ k ∨ nameChar (rest.headD 0) = false then some rest else none) := by
  have size := h.len
  unfold allowance at enough
  obtain ⟨a, rfl⟩ : ∃ a, gas = a + 7 + 15 + 2 + 3 := ⟨gas-27, by omega⟩
  obtain ⟨t, ready, run⟩ := width h (a + 7 + 15 + 2)
  rw [run]
  by_cases wide : 4 ≤ k
  · rw [ite_eq_left wide, ite_eq_left (Or.inl wide)]
    obtain ⟨j, g, u, kept, spare, go⟩ := ready.accept (a+17)
    exact ⟨j, g, u, kept, by unfold allowance; omega, go⟩
  rw [ite_eq_right wide, more (at2636 _), more (at2640 _), get_put, ite_eq_left rfl, read_put]
  obtain ⟨g, u, left, seen, decision⟩ :=
    Probe.test boundary_valid ready.read.1 ready.read.2 (follows _) (a+7)
  change Result _ _ _ _ _ _ (exec (a + 7 + boundary.cost) boundary.pc (read20 t)) _
  rw [decision]
  cases eq : nameChar (rest.headD 0) with
  | true =>
    rw [ite_eq_left rfl, ite_eq_right (by simp [wide])]
    exact ⟨_, _, _, seen.toTape, by unfold allowance; omega, rfl⟩
  | false =>
    rw [ite_eq_right (show ¬false = true by decide), ite_eq_left (Or.inr rfl)]
    obtain ⟨k, rfl⟩ := splitGas g 7
    obtain ⟨j, g, v, kept, spare, go⟩ := seen.accept k
    exact ⟨j, g, v, kept, by unfold allowance; omega, go⟩

end GWBasic.Proofs.Interactive.Entry.Scan.Names.Go
