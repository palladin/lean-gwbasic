import GWBasic.Proofs.Interactive.Language
import GWBasic.Proofs.Interactive.Memory

/-! Before the first token, the scanner finds the NUL and overwrites
trailing ASCII spaces with zero. It must stop at X4, even when the
whole body of a numbered edit consists of spaces. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars pos)

namespace Trim

verify_pc 208 .. 288

variable {s : CPU.State} {line text front : List UInt8} {w : Spec.Workspace}
  {n : Nat}

theorem wide_eq (b : UInt8) {k : Nat} (small : k < 256) :
    CPU.widen b = .ofNat 64 k ↔ b.toNat = k := by
  rw [← BitVec.toNat_inj, Reader.wide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem at_end (ok : LineOK line) (h : Prepared w line s n)
    (sub : text <:+ line) (cursor : s.get .X2 = pos line text) (gas : Nat) :
    ∃ t, Prepared w line t n ∧ t.get .X4 = s.get .X4 ∧
      t.get .X2 = .ofNat 64 line.length ∧
      exec (gas + 4 + text.length * 6) 212 s = exec gas 236 t := by
  induction text generalizing s with
  | nil =>
    obtain ⟨small, read⟩ := Reader.readAt ok h sub
    rw [List.length_nil, Nat.zero_mul, Nat.add_zero, more (at212 _), cursor, small,
      more (at216 _), get_put, ite_eq_left rfl, read_put, read, more (at220 _), more (at224 _)]
    let t := compared ((s.put .X27 (pos line [])).put .X1 (CPU.widen 0)) .X1 0
    have test : t.equal = true := by
      simp [t, compared, get_put, CPU.widen]
    refine ⟨t, h.keep rfl ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [t, get_compared, get_put]
    · simp [t, get_compared, get_put]
    · simp [t, get_compared, get_put, cursor, pos]
    · exact congrArg (fun pc => exec gas pc t) (ite_eq_left test)
  | cons b tail ih =>
    have nz : CPU.widen b ≠ 0 := by
      have hb := (ok.printable b (sub.subset List.mem_cons_self)).1
      rw [Ne, ← BitVec.toNat_inj, Reader.wide]
      change b.toNat ≠ 0
      omega
    obtain ⟨small, read⟩ := Reader.readAt ok h sub
    let a := pos line (b :: tail)
    let t := compared ((s.put .X27 a).put .X1 (CPU.widen b)) .X1 0
    let u := t.put .X2 (pos line tail)
    have kept : Prepared w line u n := by
      refine h.keep rfl ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [u, t, get_compared, get_put]
    obtain ⟨v, hv, start, endPos, run⟩ :=
      ih kept ((List.suffix_cons b tail).trans sub) (by simp [u, get_put])
    refine ⟨v, hv, start.trans (by simp [u, t, get_compared, get_put]), endPos, ?_⟩
    rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, more (at212 _), cursor, small,
      more (at216 _), get_put, ite_eq_left rfl, read_put, read, more (at220 _), more (at224 _)]
    change exec (_ + 2) (if t.equal then 236 else 228) t = _
    have test : ¬t.equal = true := by
      simp [t, compared, get_put]
      exact nz
    rw [ite_eq_right test, more (at228 _),
      show t.get .X2 = pos line (b :: tail) by simp [t, get_compared, get_put, cursor],
      Reader.pos_step sub, more (at232 _)]
    exact run

private def trimmed (xs : List UInt8) := (xs.dropWhile (· == 32)).reverse

private theorem eqSpace (b : UInt8) : CPU.widen b = 32 ↔ b = 32 := by
  rw [← BitVec.toNat_inj, Reader.wide, ← UInt8.toNat_inj]
  rfl

private theorem backwards (rev : List UInt8) (ok : LineOK (front ++ rev.reverse))
    (h : Prepared w (front ++ rev.reverse) s n) (start : s.get .X4 = .ofNat 64 front.length)
    (stop : s.get .X2 = .ofNat 64 (front ++ rev.reverse).length) (gas : Nat) :
    ∃ t g, Prepared w (front ++ trimmed rev) t n ∧ t.get .X4 = .ofNat 64 front.length ∧
      gas ≤ g ∧ exec (gas + 2 + rev.length * 10) 236 s = exec g 276 t := by
  induction rev generalizing s with
  | nil =>
    let t := compared s .X2 (s.get .X4)
    have test : t.equal = true := by simp [t, compared, stop, start]
    refine ⟨t, gas, h.keep rfl (fun _ _ => rfl), start, Nat.le_refl _, ?_⟩
    rw [List.length_nil, Nat.zero_mul, Nat.add_zero, more (at236 _), BitVec.shiftLeft_zero,
      more (at240 _), ite_eq_left test]
  | cons b tail ih =>
    let xs := front ++ tail.reverse
    rw [List.reverse_cons, ← List.append_assoc] at h ok stop
    have length : xs.length < 256 := by
      have := ok.bound
      change (xs ++ [b]).length ≤ 255 at this
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    let a := BitVec.ofNat 64 xs.length
    have step : s.get .X2 - 1 = a := by
      change s.get .X2 = .ofNat 64 (xs ++ [b]).length at stop
      rw [stop, List.length_append, List.length_singleton, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel a 1
    let t := compared s .X2 (s.get .X4)
    have ne : ¬t.equal = true := by
      change ¬(s.get .X2 == s.get .X4) = true
      rw [beq_iff_eq, stop, start, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold xs at length
      simp only [List.length_append, List.length_reverse, List.length_singleton] at *
      omega
    have read : s.read a = b := by
      have last := (bytesAt.append.mp (bytesAt.append.mp h.buffer).1).2
      rw [Nat.zero_add] at last
      exact (bytesAt.cons.mp last).1
    let u := compared (((t.put .X2 a).put .X27 a).put .X1 (CPU.widen b)) .X1 32
    have ready : Prepared w (xs ++ [b]) u n := by
      refine h.keep rfl ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [u, t, get_compared, get_put]
    have cursor : u.get .X4 = .ofNat 64 front.length := by
      simp [u, t, get_compared, get_put, start]
    have test : (!u.equal) = true ↔ b ≠ 32 := by
      change (!((((t.put .X2 a).put .X27 a).put .X1 (CPU.widen b)).get .X1 == 32)) = true ↔ _
      rw [get_put, ite_eq_left rfl, Bool.not_eq_true', beq_eq_false_iff_ne, Ne, Ne, eqSpace]
    have run : exec (gas + 2 + (b :: tail).length * 10) 236 s =
        exec (gas + 2 + tail.length * 10 + 3) (if !u.equal then 276 else 264) u := by
      rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, more (at236 _),
        BitVec.shiftLeft_zero, more (at240 _), ite_eq_right ne, more (at244 _),
        get_compared, step, more (at248 _), get_put, ite_eq_left rfl,
        show mask a = a from small_mask (by omega), more (at252 _), get_put, ite_eq_left rfl,
        read_put, read_put, read_compared, read, more (at256 _), more (at260 _)]
    rw [run]
    by_cases space : b = 32
    · have off : ¬(!u.equal) = true := fun yes => (test.mp yes) space
      rw [ite_eq_right off, more (at264 _), more (at268 _), get_put, ite_eq_right (by decide),
        show u.get .X27 = a by simp [u, get_compared, get_put],
        get_put, ite_eq_left rfl, more (at272 _)]
      let v := u.put .X0 0
      have before : Prepared w (xs ++ [b]) v n := by
        refine ready.keep rfl ?_
        intro r hr
        have ne : XReg.X0 ≠ r := fun eq => by subst r; revert hr; decide
        rw [show v = u.put .X0 0 from rfl, get_put, ite_eq_right ne]
      have smaller : LineOK xs := by simpa [xs] using ok.erase
      have left : v.get .X4 = .ofNat 64 front.length := by simp [v, get_put, cursor]
      have right : v.get .X2 = a := by simp [v, u, get_compared, get_put]
      obtain ⟨z, g, work, beginAt, enough, run'⟩ :=
        ih smaller (before.shrink length) left right
      rw [show trimmed (b :: tail) = trimmed tail by simp [trimmed, space]]
      exact ⟨z, g, work, beginAt, enough, run'⟩
    · rw [ite_eq_left (test.mpr space),
        show front ++ trimmed (b :: tail) = xs ++ [b] by
          simp [trimmed, space, xs]]
      exact ⟨u, _, ready, cursor, by omega, rfl⟩

private theorem same_chars (xs : List UInt8) :
    chars (trimmed xs.reverse) = Spec.Tokenizer.trim (chars xs) := by
  have space : ((· == ' ') ∘ fun b : UInt8 => Char.ofNat b.toNat) = (· == 32) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_iff_eq, ← Char.toNat_inj, Reader.char_code, ← UInt8.toNat_inj]
    rfl
  unfold chars trimmed Spec.Tokenizer.trim
  rw [List.map_reverse, ← List.map_reverse (l := xs), List.dropWhile_map, space]

private theorem finish (h : Prepared w line s n) (gas : Nat) :
    ∃ t, Prepared w line t n ∧ t.get .X2 = s.get .X4 ∧ t.get .X3 = 61440 ∧
      t.get .X12 = 0 ∧ exec (gas + 4) 276 s = exec gas 296 t := by
  rw [more (at276 _), more (at280 _), more (at284 _), more (at288 _)]
  refine ⟨((s.put .X2 (s.get .X4)).put .X3 61440).put .X12 0, h.keep rfl ?_, ?_, ?_, ?_, rfl⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [get_put]
  all_goals simp [get_put]

/-- Gas available at the scan loop even for a full line. -/
def budget := Reader.available - (16 * capacity + 11)

theorem prepare (sc : Scanner w line) (ok : LineOK line) :
    ∃ (xs : List UInt8) (i : Nat) (t : CPU.State) (g : Nat),
      chars xs = Spec.Tokenizer.trim (chars sc.text) ∧ LineOK xs ∧
      Stored w t ∧ t.get .X11 = .ofNat 64 (1024 + Spec.used w.lines) ∧
      t.get .X24 = 0 ∧ t.get .X13 = 0 ∧ t.get .X7 = .ofNat 64 (sc.number.getD 65535) ∧
      i + xs.length ≤ capacity ∧ bytesAt t i (xs ++ [0]) ∧
      t.get .X2 = .ofNat 64 i ∧ t.get .X3 = 61440 ∧ t.get .X12 = 0 ∧
      budget ≤ g ∧ sc.run = exec g 296 t := by
  have len := Nat.le_trans sc.suffix.length_le ok.bound
  have enough := sc.enough
  have reserve : budget + 11 + sc.text.length * 16 ≤ sc.gas := by
    unfold budget Reader.available slice capacity
    unfold Reader.available slice capacity at enough
    unfold capacity at len
    omega
  obtain ⟨gas, floor, steps⟩ : ∃ gas, budget ≤ gas ∧
      sc.gas = gas + 4 + 2 + sc.text.reverse.length * 10 + 4 + sc.text.length * 6 + 1 := by
    refine ⟨sc.gas - (11 + sc.text.length * 16), by omega, ?_⟩
    rw [List.length_reverse]
    omega
  let s := sc.state.put .X2 (sc.state.get .X4)
  have init : Prepared w line s (sc.number.getD 65535) := by
    refine sc.work.keep rfl ?_
    intro r hr
    have ne : XReg.X2 ≠ r := fun eq => by subst r; revert hr; decide
    simp only [s, get_put, ite_eq_right ne]
  obtain ⟨u, h, start, stop, run⟩ :=
    at_end ok init sc.suffix (by simp [s, get_put, sc.cursor])
      (gas + 4 + 2 + sc.text.reverse.length * 10)
  obtain ⟨left, pieces⟩ := sc.suffix
  have eq : left ++ sc.text.reverse.reverse = line := by rw [List.reverse_reverse, pieces]
  have source : u.get .X4 = .ofNat 64 left.length := by
    rw [start, show s.get .X4 = sc.state.get .X4 by simp [s, get_put], sc.cursor]
    simp [pos, ← pieces]
  obtain ⟨v, g, kept, cursor, gas', run'⟩ := backwards sc.text.reverse
    (front := left) (by rwa [eq]) (by rwa [eq] : Prepared w _ u (sc.number.getD 65535))
    source (by rwa [eq]) (gas + 4)
  let xs := trimmed sc.text.reverse
  have sub : xs.Sublist sc.text := by
    have hs := (List.dropWhile_sublist (l := sc.text.reverse) (· == 32)).reverse
    rw [List.reverse_reverse] at hs
    exact hs
  have size := sub.length_le
  have fits : left.length + xs.length ≤ capacity := by
    have old := ok.bound
    rw [← pieces, List.length_append] at old
    omega
  obtain ⟨k, rfl⟩ := splitGas g 4
  obtain ⟨t, ready, x2, x3, x12, done⟩ := finish kept k
  have mem := ready.buffer
  rw [List.append_assoc, bytesAt.append, Nat.zero_add] at mem
  refine ⟨xs, left.length, t, k, same_chars _, ⟨by omega, fun b hb =>
    ok.printable b (sc.suffix.subset (sub.subset hb))⟩,
    ready.stored, ready.limit, ready.direct, ready.column, ready.number,
    fits, mem.2, x2.trans cursor, x3, x12, by omega, ?_⟩
  rw [Scanner.run, steps, more (at208 _)]
  exact run.trans (run'.trans done)

end Trim
end GWBasic.Proofs.Interactive.Entry
