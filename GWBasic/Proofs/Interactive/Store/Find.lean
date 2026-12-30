import GWBasic.Proofs.Interactive.Writes
import GWBasic.Proofs.Interactive.Store.Walk

/-! findLine returns the first record at or above the requested number.
At end of program X5 holds the reserved sentinel 65535. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)

verify_pc L.findLine .. L.seekRecord_40
verify_pc L.seekOther_8 .. L.foundRecord

structure Listing (ls : List Line) : Prop where
  number : ∀ l ∈ ls, l.number ≤ 65529
  source : ∀ l ∈ ls, Source l.body

abbrev records (ls : List Line) := ls.flatMap record
def before (ls : List Line) (n : Nat) := ls.takeWhile (·.number < n)
def after (ls : List Line) (n : Nat) := ls.dropWhile (·.number < n)
def first (ls : List Line) := (ls.head?.map (·.number)).getD 65535

variable {s : CPU.State} {ls rs : List Line} {l : Line} {i n : Nat}

theorem Listing.sub (h : Listing ls) (sub : rs ⊆ ls) : Listing rs :=
  ⟨fun l hl => h.number l (sub hl), fun l hl => h.source l (sub hl)⟩

theorem Listing.tail (h : Listing (l :: ls)) : Listing ls :=
  h.sub (fun _ hx => List.mem_cons_of_mem _ hx)

theorem split_lines (ls : List Line) (n : Nat) : before ls n ++ after ls n = ls :=
  List.takeWhile_append_dropWhile

theorem drop_before (ls : List Line) (n : Nat) : ls.drop (before ls n).length = after ls n := by
  conv => lhs; arg 2; rw [← split_lines ls n]
  simp

theorem header (h : n ≤ 65535) :
    CPU.widen n.toUInt8 + (CPU.widen (n >>> 8).toUInt8 <<< 8) = .ofNat 64 n := by
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    CPU.widen, CPU.widen, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, Nat.shiftRight_eq_div_pow]
  change ((n % 256) + (((n/256) % 256) * 256) % 2^64) % 2^64 = n % 2^64
  omega

theorem ofNat_ge {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x ≤ .ofNat 64 y ↔ x ≤ y := by
  rw [BitVec.ofNat_le_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ofNat_eq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x = .ofNat 64 y ↔ x = y := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem readNumber (gas : Nat) (small : i + 1 < 65536) (bound : n ≤ 65535)
    (pos : s.get .X10 = .ofNat 64 i) (buf : bytesAt s i (littleEndian n 2)) :
    ∃ a : CPU.State, exec (gas+6) pc%L.seekRecord_8 s = exec gas pc%L.seekRecord_32 a ∧
      Frame s a [.X27, .X20, .X5] ∧ a.get .X5 = .ofNat 64 n := by
  change bytesAt s i [n.toUInt8, (n >>> 8).toUInt8] at buf
  obtain ⟨lo, hi⟩ := bytesAt.cons.mp buf
  have high := (bytesAt.cons.mp hi).1
  have next : BitVec.ofNat 64 i + 1 = .ofNat 64 (i+1) := by rw [BitVec.ofNat_add]; rfl
  store_pc L.seekRecord_8 .. L.seekRecord_28
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  · simp only [get_put, read_put, pos, ite_true, show XReg.X20 ≠ .X5 by decide,
      show XReg.X27 ≠ .X5 by decide, show XReg.X27 ≠ .X10 by decide,
      show XReg.X5 ≠ .X10 by decide, show XReg.X27 ≠ .X20 by decide,
      ite_false, small_mask (show i < 65536 by omega), lo, next, small_mask small, high, header bound]

abbrev findRegs : List XReg := [.X10, .X5, .X20, .X27]

private theorem seekRecord (gas reserve : Nat) (ok : Listing ls) (bound : n ≤ 65535)
    (budget : reserve + 11 + 11 * (records (before ls n)).length ≤ gas)
    (fits : i + (records ls).length ≤ 61324)
    (pos : s.get .X10 = .ofNat 64 i) (limit : s.get .X11 = .ofNat 64 (i + (records ls).length))
    (number : s.get .X7 = .ofNat 64 n) (buf : bytesAt s i (records ls)) :
    ∃ g a, reserve ≤ g ∧ exec gas pc%L.seekRecord s = exec g (CPU.returnPC s .X30) a ∧
      Frame s a findRegs ∧ a.get .X10 = .ofNat 64 (i + (records (before ls n)).length) ∧
      a.get .X5 = .ofNat 64 (first (after ls n)) := by
  induction ls generalizing i s gas with
  | nil =>
    obtain ⟨k, rfl⟩ := splitGas gas 4
    rw [more (step%L.seekRecord _), more (step%L.seekRecord_4 _), BitVec.shiftLeft_zero, compared_ge, limit, pos, ite_eq_left (by simp [records]),
      more (step%L.noRecord _), more (step%L.foundRecord _)]
    let t := (compared s .X10 (.ofNat 64 (i+(records []).length))).put .X5 65535
    have fr : Frame s t findRegs := Frame.refl.cmp.put (by decide)
    refine ⟨k, t, by omega, by change exec k (CPU.returnPC t .X30) t = _; rw [fr.ret], fr, ?_, ?_⟩
    · simp [t, records, before, get_put, get_compared, pos]
    · unfold t; rw [get_put, ite_eq_left rfl]; rfl
  | cons l ls ih =>
    have small := ok.number l (by simp)
    have valid := source_ok (ok.source l (by simp))
    have rlen : (record l).length = 2 + (l.body.flatMap tokenBytes).length + 1 := by
      simp only [record, List.length_append]; rfl
    change bytesAt s i (record l ++ records ls) at buf
    obtain ⟨line, tail⟩ := bytesAt.append.mp buf
    rw [record, List.append_assoc, bytesAt.append] at line
    have size : (records (l :: ls)).length = (record l).length + (records ls).length :=
      List.length_append
    have ne : ¬ (s.get .X11 ≤ s.get .X10) := by
      rw [limit, pos, ofNat_ge (by omega) (by omega)]
      omega
    obtain ⟨k, rfl⟩ := splitGas gas 11
    let a := compared s .X10 (s.get .X11)
    obtain ⟨b, read, keep, value⟩ := readNumber (s := a) (k+3) (by omega)
      (by omega : l.number ≤ 65535) pos line.1
    let c := compared b .X5 (b.get .X7)
    have fr : Frame s c findRegs :=
      (Frame.refl.cmp.trans (keep.weaken (by decide))).cmp
    have test : c.ge = true ↔ n ≤ l.number := by
      rw [show c = compared _ _ _ from rfl, compared_ge, decide_eq_true_eq, value,
        keep.reg _ (by decide), show a.get .X7 = _ from number, ofNat_ge (by omega) (by omega)]
    have step : exec (k+11) pc%L.seekRecord s = exec (k+1) (if c.ge then pc%L.foundRecord else pc%L.seekRecord_40) c := by
      rw [more (step%L.seekRecord _), more (step%L.seekRecord_4 _), BitVec.shiftLeft_zero, compared_ge, ite_eq_right (by simpa using ne)]
      refine read.trans ?_
      rw [more (step%L.seekRecord_32 _), BitVec.shiftLeft_zero, more (step%L.seekRecord_36 _)]
    rw [step]
    by_cases hit : n ≤ l.number
    · rw [ite_eq_left (test.mpr hit), more (step%L.foundRecord _), fr.ret]
      have h : ¬l.number < n := by omega
      refine ⟨_, _, by omega, rfl, fr, ?_, ?_⟩
      · simp [before, records, h, c, get_compared, keep.reg .X10 (by decide), a, pos]
      · simp [after, h, first, c, get_compared, value]
    have lt : l.number < n := by omega
    have p : before (l :: ls) n = l :: before ls n := by simp [before, lt]
    have q : after (l :: ls) n = after ls n := by simp [after, lt]
    rw [p, show (records (l :: before ls n)).length = (record l).length +
      (records (before ls n)).length from List.length_append] at budget ⊢
    rw [ite_eq_right (mt test.mp hit), more (step%L.seekRecord_40 _), q]
    let d := c.put .X10 (c.get .X10 + 2)
    have saved : Frame s d findRegs := fr.put (by decide)
    have cursor : d.get .X10 = .ofNat 64 (i+2) := by
      rw [show d = c.put _ _ from rfl, get_put, ite_eq_left rfl,
        show c.get .X10 = _ from (keep.reg .X10 (by decide)).trans pos, BitVec.ofNat_add]
      rfl
    obtain ⟨g, u, spare, skip, passed, last⟩ := seekNext.run valid k
      (reserve + 11 + 11 * (records (before ls n)).length + 1)
      (by omega) (by omega) cursor (line.2.same saved.mem)
    have frame : Frame s u findRegs := saved.trans (passed.weaken (by decide))
    rw [show i + 2 + (l.body.flatMap tokenBytes).length + 1 = i + (record l).length by omega] at last
    obtain ⟨m, rfl⟩ := splitGas g 1
    have next : exec (m+1) pc%L.seekOther_8 u = exec m pc%L.seekRecord u := more (step%L.seekOther_8 u)
    obtain ⟨g', v, left, run, frame', idx, found⟩ := ih m ok.tail (by omega) (by omega) last
      (by rw [frame.reg _ (by decide), limit, size, Nat.add_assoc])
      ((frame.reg _ (by decide)).trans number) (tail.same frame.mem)
    rw [frame.ret] at run
    exact ⟨g', v, left, skip.trans (next.trans run), frame.trans frame',
      by rw [← Nat.add_assoc]; exact idx, found⟩

theorem findLine (gas reserve : Nat) (ok : Listing ls) (bound : n ≤ 65535)
    (budget : reserve + 12 + 11 * (records (before ls n)).length ≤ gas)
    (fits : (records ls).length ≤ 60300)
    (limit : s.get .X11 = .ofNat 64 (1024 + (records ls).length))
    (number : s.get .X7 = .ofNat 64 n) (buf : bytesAt s 1024 (records ls)) :
    ∃ g a, reserve ≤ g ∧ exec gas pc%L.findLine s = exec g (CPU.returnPC s .X30) a ∧
      Frame s a findRegs ∧ a.get .X10 = .ofNat 64 (1024 + (records (before ls n)).length) ∧
      a.get .X5 = .ofNat 64 (first (after ls n)) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1
  let t := s.put .X10 1024
  have fr : Frame s t findRegs := Frame.refl.put (by decide)
  have pos : t.get .X10 = .ofNat 64 1024 := by unfold t; rw [get_put, ite_eq_left rfl]; rfl
  obtain ⟨g, a, lo, run, frame, idx, val⟩ := seekRecord k reserve ok bound (by omega)
    (by omega) pos ((fr.reg _ (by decide)).trans limit)
    ((fr.reg _ (by decide)).trans number) (buf.same fr.mem)
  rw [fr.ret] at run
  exact ⟨g, a, lo, (more (step%L.findLine s)).trans run, fr.trans frame, idx, val⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Store
