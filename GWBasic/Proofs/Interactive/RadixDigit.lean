import GWBasic.Proofs.Interactive.RadixBlocks

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars tokens)

variable {w : Environment} {n i gas : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

both_images
theorem branch {d : Decision} (ok : d.Valid exec) (h : Tape w n i xs out target s)
    (floor : Nat) (room : floor + d.cost ≤ gas) :
    ∃ (g : Nat) (t : CPU.State), floor ≤ g ∧ Tape w n i xs out target t ∧
      (∀ r : XReg, r ≠ .X1 → t.get r = s.get r) ∧
      t.get .X1 = (d.eval (s.get .X1) (s.get .X8)).2 ∧
      exec gas d.pc s = exec g (d.eval (s.get .X1) (s.get .X8)).1 t := by
  obtain ⟨g, t, enough, mem, kept, value, run⟩ := ok.run s gas floor room
  refine ⟨g, t, enough, h.keep mem ?_, kept, value, run⟩
  intro r hr
  apply kept
  rintro rfl
  revert hr
  decide

end_images

theorem Tape.advance (h : Tape w n i (b :: xs) out target s) :
    Tape w n (i+1) xs out target (s.put .X2 (s.get .X2 + 1)) := by
  have bound := h.bound
  have space := h.space
  rw [List.length_cons] at bound space
  refine ⟨h.toBase.keep rfl ?_,
    ⟨by omega, fun c hc => h.legal.printable c (List.mem_cons_of_mem _ hc)⟩,
    by omega, by omega, (bytesAt.cons.mp h.input).2, h.staged, ?_, ?_, ?_⟩
  · intro r hr
    rw [get_put, ite_eq_right (by rintro rfl; revert hr; decide)]
  · rw [get_put, ite_eq_left rfl, h.source, BitVec.ofNat_add]; rfl
  all_goals simp [get_put, h.dest, h.flag]

def loaded (s : CPU.State) :=
  let a := mask (s.get .X2)
  (s.put .X27 a).put .X1 (CPU.widen (s.read a))

theorem Tape.load (h : Tape w n i xs out target s) :
    Tape w n i xs out target (loaded s) := (h.put .X27 _).put .X1 _

theorem loaded_byte (h : Tape w n i xs out target s) :
    (loaded s).get .X1 = CPU.widen (xs.headD 0) := by
  simp [loaded, get_put, h.source, h.here.1, h.here.2]

theorem loaded_reg (s : CPU.State) (r : XReg) (free : r ≠ .X1 ∧ r ≠ .X27 := by decide) :
    (loaded s).get r = s.get r := by
  simp [loaded, get_put, Ne.symm free.1, Ne.symm free.2]

both_images
namespace Radix

def base (hex : Bool) : Spec.Token := if hex then .hex else .octal
def tag (hex : Bool) : Word := if hex then 12 else 11
def digit (hex : Bool) (b : UInt8) := Spec.Tokenizer.radixDigit (base hex) (char b)

set_option maxHeartbeats 5000000 in
theorem digit_spec : ∀ hex : Bool, ∀ b : UInt8,
    (digitCase.eval (CPU.widen b) (tag hex)).1 = (if digit hex b then pc%L.radixCopy else pc%L.scan) ∧
    (digit hex b → (digitCase.eval (CPU.widen b) (tag hex)).2 = CPU.widen (upper b)) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem look_spec : ∀ hex : Bool, ∀ b : UInt8,
    (lookDigit.eval (CPU.widen (upper b)) (tag hex)).1 =
      (if digit hex b then pc%L.skipZero else pc%L.lastZero) := by
  decide +kernel

theorem empty_digit (hex : Bool) : digit hex 0 = false := by cases hex <;> decide

theorem step (h : Tape w n i xs out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (val : s.get .X1 = CPU.widen (xs.headD 0)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Tape w n i xs out target t ∧ t.get .X8 = tag hex ∧
      (digit hex (xs.headD 0) → t.get .X1 = CPU.widen (upper (xs.headD 0))) ∧
      exec (gas + 15) pc%L.radixDigit s = exec g (if digit hex (xs.headD 0) then pc%L.radixCopy else pc%L.scan) t := by
  obtain ⟨g, t, enough, ready, keep, byte, run⟩ := branch digitCase_valid h gas
    (gas := gas + 15) (Nat.le_refl _)
  rw [reg, val] at byte run
  rw [(digit_spec hex _).1] at run
  exact ⟨g, t, enough, ready, (keep .X8 (by decide)).trans reg,
    fun yes => byte.trans ((digit_spec hex _).2 yes), run⟩

theorem nextDigit (h : Tape w n i (b :: xs) out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (val : s.get .X1 = CPU.widen (upper b)) (gas : Nat) :
    ∃ t, Tape w n (i+1) xs (out ++ [upper b]) target t ∧ t.get .X8 = tag hex ∧
      t.get .X1 = CPU.widen (xs.headD 0) ∧ exec (gas + 7) pc%L.radixCopy s = exec gas pc%L.radixDigit t := by
  rw [copy.push h val, more (step%L.radixCopy_16 _), more (step%L.radixNext _), more (step%L.radixNext_4 _), get_put,
    ite_eq_left rfl, read_put]
  exact ⟨_, (h.push (upper b)).load, (loaded_reg _ .X8).trans ((push_reg _ _ _ _ .X8).trans reg),
    loaded_byte (h.push _), rfl⟩

theorem digits (h : Tape w n i xs out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (val : s.get .X1 = CPU.widen (xs.headD 0)) (gas : Nat) :
    let ds := xs.takeWhile (digit hex)
    Reached w n (xs.drop ds.length) (out ++ ds.map upper) target pc%L.scan gas
      (exec (gas + 15 + ds.length * 22) pc%L.radixDigit s) := by
  induction xs generalizing s i out gas with
  | nil =>
    obtain ⟨g, t, enough, ready, _, _, run⟩ := step h hex reg val gas
    rw [List.headD_nil, empty_digit, ite_eq_right (by decide)] at run
    simpa using (show Reached w n [] out target pc%L.scan gas (exec (gas + 15) pc%L.radixDigit s) from
      ⟨_, _, _, ready, enough, run⟩)
  | cons b xs ih =>
    dsimp only
    rw [List.takeWhile_cons]
    split
    · rename_i valid
      simp only [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, List.map_cons, List.drop_succ_cons]
      let cost := (xs.takeWhile (digit hex)).length * 22
      obtain ⟨g, t, enough, ready, tag', byte, run⟩ := step h hex reg val (gas + cost + 22)
      rw [List.headD_cons, ite_eq_left valid] at run
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 15 + cost + 7 := ⟨g - (22 + cost), by omega⟩
      obtain ⟨u, kept, tag'', head, go⟩ := nextDigit ready hex tag' (byte valid) (k + 15 + cost)
      obtain ⟨j, a, v, result, room, rest⟩ := ih kept tag'' head k
      refine ⟨j, a, v, ?_, by omega, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using result
      · rw [show gas + 15 + (xs.takeWhile (digit hex)).length * 22 + 22 =
            gas + cost + 22 + 15 by unfold cost; omega, run, go]
        exact rest
    · rename_i invalid
      obtain ⟨g, t, enough, ready, _, _, run⟩ := step h hex reg val gas
      rw [List.headD_cons, ite_eq_right invalid] at run
      simp only [List.map_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, List.drop_zero, List.append_nil]
      exact ⟨_, _, _, ready, enough, run⟩

end Radix
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
