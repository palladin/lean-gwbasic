import GWBasic.Proofs.Interactive.RadixZeros

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Radix

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars tokens)

variable {w : Environment} {n i gas : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State}

def isHex (xs : List UInt8) := upper (xs.headD 0) == 72
def body (xs : List UInt8) :=
  if isHex xs || upper (xs.headD 0) == 79 then xs.tail else xs

theorem body_length (xs : List UInt8) : (body xs).length ≤ xs.length := by
  unfold body
  split <;> simp

private theorem prefixFold (b : UInt8) (v : Word) :
    prefixCase.eval (CPU.widen b) v = (pc%L.octalPrefix, CPU.widen (upper b)) := by
  have check : ∀ b : UInt8, prefixCase.eval (CPU.widen b) 0 =
      (pc%L.octalPrefix, CPU.widen (upper b)) := by decide +kernel
  exact check b

private theorem beginPrefix (h : Tape w n i (38 :: xs) out target s) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Tape w n (i+1) xs out target t ∧
      t.get .X1 = CPU.widen (upper (xs.headD 0)) ∧ exec (gas + 8) pc%L.basedPrefix s = exec g pc%L.octalPrefix t := by
  obtain ⟨g, t, enough, ready, _, val, run⟩ :=
    branch prefixCase_valid h.advance.load gas (gas := gas+5) (Nat.le_refl _)
  rw [loaded_byte h.advance, prefixFold] at val run
  refine ⟨g, t, enough, ready, val, ?_⟩
  rw [more (step%L.basedPrefix _), more (step%L.basedPrefix_4 _), more (step%L.basedPrefix_8 _), get_put, ite_eq_left rfl, read_put]
  simp only [loaded, get_put, ite_true, read_put] at run ⊢
  exact run

private theorem consume {b : UInt8} (h : Tape w n i xs out target s)
    (test : upper (xs.headD 0) = b) (nz : b ≠ 0) :
    Tape w n (i+1) xs.tail out target (s.put .X2 (s.get .X2 + 1)) := by
  cases xs with
  | nil => exact False.elim (nz test.symm)
  | cons => exact h.advance

private theorem selectBase (h : Tape w n i xs out target s)
    (val : s.get .X1 = CPU.widen (upper (xs.headD 0))) (gas : Nat) :
    ∃ j g t, gas ≤ g ∧ Tape w n j (body xs) out target t ∧ t.get .X8 = tag (isHex xs) ∧
      exec (gas + 7) pc%L.octalPrefix s = exec g pc%L.saveRadix t := by
  let t := compared (s.put .X8 11) .X1 79
  have ready := (h.put .X8 11).cmp .X1 79
  have reg : t.get .X1 = CPU.widen (upper (xs.headD 0)) := by
    simp [t, get_compared, get_put, val]
  have oct : t.equal = true ↔ upper (xs.headD 0) = 79 := by
    change (t.get .X1 == 79) = true ↔ _
    rw [beq_iff_eq, reg]
    exact byte_eq (b := _) (v := 79)
  rw [more (step%L.octalPrefix _), more (step%L.octalPrefix_4 _), more (step%L.octalPrefix_8 _)]
  by_cases o : upper (xs.headD 0) = 79
  · have off : (!(compared (t.put .X2 (t.get .X2 + 1)) .X1 72).equal) = true := by
      simp only [compared, get_put, ite_eq_right (show XReg.X2 ≠ .X1 by decide), reg, o]; rfl
    rw [oct.mpr o, ite_eq_right (by decide), more (step%L.octalPrefix_12 _), more (step%L.hexPrefix _), more (step%L.hexPrefix_4 _), ite_eq_left off]
    rw [show body xs = xs.tail by rw [body, o]; simp, show isHex xs = false by rw [isHex, o]; rfl]
    refine ⟨_, gas+1, _, Nat.le_succ _, (consume ready o (by decide)).cmp .X1 72, ?_, rfl⟩
    simp [get_compared, get_put, tag]
  · have off : (!t.equal) = true := by rw [Bool.not_eq_true', ← Bool.not_eq_true, oct]; exact o
    rw [ite_eq_left off, more (step%L.hexPrefix _), more (step%L.hexPrefix_4 _)]
    let u := compared t .X1 72
    have hex : u.equal = true ↔ upper (xs.headD 0) = 72 := by
      change (t.get .X1 == 72) = true ↔ _
      rw [beq_iff_eq, reg]
      exact byte_eq (b := _) (v := 72)
    by_cases yes : upper (xs.headD 0) = 72
    · rw [hex.mpr yes, ite_eq_right (by decide), more (step%L.hexPrefix_8 _), more (step%L.hexPrefix_12 _)]
      rw [show body xs = xs.tail by rw [body, isHex, yes]; rfl, show isHex xs = true by rw [isHex, yes]; rfl]
      refine ⟨_, gas, _, Nat.le_refl _, consume ((ready.cmp .X1 72).put .X8 12) yes (by decide), ?_, rfl⟩
      simp [get_put, tag]
    · have off' : (!u.equal) = true := by rw [Bool.not_eq_true', ← Bool.not_eq_true, hex]; exact yes
      rw [ite_eq_left off', show body xs = xs by rw [body, isHex, beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr o]; rfl,
        show isHex xs = false by exact beq_eq_false_iff_ne.mpr yes]
      refine ⟨_, gas+2, _, by omega, ready.cmp .X1 72, ?_, rfl⟩
      simp [get_compared, get_put, tag]

def marker (hex : Bool) : UInt8 := if hex then 12 else 11

theorem marker_code (hex : Bool) : tokenBytes (base hex) = [marker hex] := by
  cases hex <;> rfl

theorem consume_prefix (h : Tape w n i (38 :: xs) out target s) (gas : Nat) :
    ∃ j g t, gas ≤ g ∧ Tape w n j (body xs) (out ++ [marker (isHex xs)]) target t ∧
      t.get .X8 = tag (isHex xs) ∧ exec (gas + 18) pc%L.basedPrefix s = exec g pc%L.skipZeros t := by
  obtain ⟨g, t, room, ready, val, start⟩ := beginPrefix h (gas + 10)
  obtain ⟨k, rfl⟩ := splitGas g 7
  obtain ⟨j, a, u, spare, kept, reg, run⟩ := selectBase ready val k
  obtain ⟨r, rfl⟩ := splitGas a 3
  let b := marker (isHex xs)
  let p := BitVec.ofNat 64 (61440 + out.length)
  let v := ((u.put .X27 p).write p b).put .X3 (u.get .X3 + 1)
  have size := h.space
  have len := body_length xs
  rw [List.length_cons] at size
  have bound := kept.bound
  unfold capacity at bound
  have stored := kept.stored.scratch kept.room (.inr (by omega)) b
  have limit : v.get .X11 = .ofNat 64 (1024 + Spec.used w.work.lines) := by
    simp [v, get_put, get_write, kept.limit]
  have frame : Tape w n j (body xs) (out ++ [b]) target v := by
    refine ⟨⟨transfer stored rfl ?_ limit, limit, ?_, ?_, ?_,
      (kept.protectedBytes.write (b := b) (Nat.le_trans w.low (by decide)) kept.room (.inr (by have := w.low; omega))).same rfl, kept.notVal⟩,
      kept.legal, kept.bound, by simp only [List.length_append, List.length_singleton]; omega,
      kept.input.write (by simp; omega) kept.room (.inr (by simp; omega)),
      kept.staged.push kept.room b, ?_, ?_, ?_⟩
    all_goals simp [v, get_put, get_write, kept.direct, kept.column, kept.number, kept.source,
      kept.dest, kept.flag]
    rw [← Nat.add_assoc, BitVec.ofNat_add (x := 61440 + out.length)]
  refine ⟨j, r, v, by omega, frame, by simp [v, get_put, get_write, reg], ?_⟩
  have eq : CPU.byte (tag (isHex xs)) = b := by unfold b; cases isHex xs <;> rfl
  rw [start, run, more (step%L.saveRadix _), kept.dest, small_mask kept.room, more (step%L.saveRadix_4 _),
    get_put, ite_eq_left rfl, get_put, ite_eq_right (by decide), reg, eq,
    more (step%L.saveRadix_8 _), get_write, get_put, ite_eq_right (by decide)]

end Radix
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
