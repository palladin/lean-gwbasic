import GWBasic.Proofs.Interactive.Store.Clear

/-! A new record is a two-byte number, the staged token bytes, and
the terminating zero. Deletion writes no record. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

both_images

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)

verify_pc L.writeRecord .. L.writeRecord_56

abbrev body (l : Line) := l.body.flatMap tokenBytes
def emptyLine (l : Line) := (Spec.spaces l.body).isEmpty
def addition (l : Line) : List Line := if emptyLine l then [] else [l]
abbrev added (l : Line) := records (addition l)

theorem record_length (l : Line) : (record l).length = 3 + (body l).length := by
  simp only [record, List.length_append, body]
  change 2 + _ + 1 = _
  omega

theorem added_length (l : Line) :
    (added l).length = if emptyLine l then 0 else 3 + (body l).length := by
  unfold added addition records
  split <;> simp [record_length]

theorem added_zero (l : Line) : (added l).length = 0 ↔ emptyLine l := by
  rw [added_length]
  split <;> simp_all

variable {i n : Nat} {s : CPU.State} {l : Line}

theorem lowByte (small : n < 2^64) : CPU.byte (.ofNat 64 n) = n.toUInt8 := by
  rw [← UInt8.toNat_inj]
  change n % 2^64 % 256 = n % 256
  rw [Nat.mod_eq_of_lt small]

theorem highByte (small : n < 2^64) : CPU.byte (BitVec.ofNat 64 n / 256#64) = (n >>> 8).toUInt8 := by
  rw [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow]
  change ((BitVec.ofNat 64 n / 256).toNat % 256) = n / 256 % 256
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl

abbrev writeRegs : List XReg := [.X0, .X2, .X3, .X10, .X20, .X27]

abbrev headerRegs : List XReg := [.X0, .X10, .X20, .X27]

private theorem writeNumber (gas : Nat) (small : n ≤ 65529) (fits : i+1 < 65536)
    (num : s.get .X7 = .ofNat 64 n) (dst : s.get .X10 = .ofNat 64 i) :
    ∃ t, exec (gas+8) pc%L.writeRecord_16 s = exec gas pc%L.writeRecord_48 t ∧
      Writes s t i (littleEndian n 2) headerRegs ∧ t.get .X10 = .ofNat 64 (i+2) := by
  let a := (s.put .X27 (.ofNat 64 i)).write (.ofNat 64 i) n.toUInt8
  have wr : Writes s a i [n.toUInt8] headerRegs :=
    (Writes.byte _).before (Frame.refl.put (by decide))
  have setup : exec (gas+8) pc%L.writeRecord_16 s = exec (gas+6) pc%L.writeRecord_24 a := by
    store_pc L.writeRecord_16 .. L.writeRecord_20
    simp [a, get_put, num, dst, small_mask (show i < 65536 by omega), lowByte (by omega : n < 2^64)]
  have pos : a.get .X10 = .ofNat 64 i := by simp [a, get_write, get_put, dst]
  have next : BitVec.ofNat 64 i + 1#64 = .ofNat 64 (i+1) := by rw [BitVec.ofNat_add]
  have val := (wr.reg _ (by decide : XReg.X7 ∉ headerRegs)).trans num
  rw [setup]
  store_pc L.writeRecord_24 .. L.writeRecord_44
  simp [get_put, get_write, val, pos, next, small_mask fits, highByte (by omega : n < 2^64)]
  refine ⟨_, rfl, ?_, ?_⟩
  · let mid := ((((a.put .X10 (.ofNat 64 (i+1))).put .X0 256).put .X20
      (BitVec.ofNat 64 n / 256)).put .X27 (.ofNat 64 (i+1)))
    have fr : Frame a mid headerRegs := by unfold mid; keep_registers
    have endByte : Writes a (mid.write (.ofNat 64 (i+1)) (n >>> 8).toUInt8)
        (i+1) [(n >>> 8).toUInt8] headerRegs := (Writes.byte _).before fr
    refine (wr.join endByte).after ?_
    keep_registers
  · simp [get_put, BitVec.ofNat_add, BitVec.add_assoc]

private theorem copy (gas : Nat) (small : l.number ≤ 65529) (size : (body l).length ≤ 2295)
    (fits : i + (record l).length ≤ 61324) (num : s.get .X7 = .ofNat 64 l.number)
    (dst : s.get .X10 = .ofNat 64 i) (finish : s.get .X3 = .ofNat 64 (61440 + (body l).length))
    (buf : bytesAt s 61440 (body l ++ [0])) :
    ∃ t, exec (gas+21+8*(body l).length) pc%L.writeRecord_16 s = exec gas pc%L.edited t ∧
      Writes s t i (record l) writeRegs := by
  let bs := body l ++ [0]
  have len : bs.length = (body l).length + 1 := by simp [bs]
  rw [record_length] at fits
  obtain ⟨a, header, wr, idx⟩ := writeNumber (gas+2+8*bs.length+3) small (by omega) num dst
  let t := (a.put .X2 61440).put .X3 (a.get .X3 + 1)
  have setup : exec (gas+21+8*(body l).length) pc%L.writeRecord_16 s = exec (gas+2+8*bs.length) pc%L.moreRecord t := by
    rw [show gas+21+8*(body l).length = gas+2+8*bs.length+3+8 by omega, header]
    store_pc L.writeRecord_48 .. L.writeRecord_56
    simp [get_put, t]
  have fr : Frame a t writeRegs := by unfold t; keep_registers
  have two : (littleEndian l.number 2).length = 2 := rfl
  have w := wr.weaken (more := writeRegs) (by decide)
  have staged : bytesAt t 61440 bs := (w.after fr).preserve
    (by rw [two]; omega) buf (by rw [len]; omega) (by right; rw [two]; omega)
  have endPtr : t.get .X3 = .ofNat 64 (61440+bs.length) := by
    have old := wr.reg .X3 (by decide)
    simp [t, get_put, old, finish, len, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨u, run, moved⟩ := copyRecord.run gas (by omega : i+2 ≤ 61440)
    (by omega) (by simp [t, get_put]) (by simp [t, get_put, idx]) endPtr staged
  refine ⟨_, setup.trans run, ?_⟩
  rw [record, List.append_assoc]
  exact (w.after fr).join (moved.weaken (by decide))
abbrev editedRegs : List XReg := [.X9, .X11] ++ writeRegs

theorem writeRecord (gas reserve : Nat) (budget : reserve + 18385 ≤ gas)
    (small : l.number ≤ 65529) (size : (body l).length ≤ 2295)
    (fits : i + (added l).length ≤ 61324) (num : s.get .X7 = .ofNat 64 l.number)
    (dst : s.get .X10 = .ofNat 64 i) (finish : s.get .X3 = .ofNat 64 (61440 + (body l).length))
    (len : s.get .X6 = .ofNat 64 (added l).length)
    (buf : bytesAt s 61440 (body l ++ [0])) :
    ∃ g t, reserve ≤ g ∧ exec gas pc%L.writeRecord s = exec g pc%L.edited t ∧
      Writes s t i (added l) editedRegs ∧ t.get .X9 = s.get .X7 ∧ t.get .X11 = s.get .X8 := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  let a := compared ((s.put .X11 (s.get .X8)).put .X9 (s.get .X7)) .X6 0
  have fr : Frame s a editedRegs := by unfold a; keep_registers
  have cur : a.get .X9 = s.get .X7 := by simp [a, get_put, get_compared]
  have endPtr : a.get .X11 = s.get .X8 := by simp [a, get_put, get_compared]
  have eq : a.equal = true ↔ emptyLine l := by
    change (a.get .X6 == 0) = true ↔ _
    rw [beq_iff_eq, fr.reg _ (by decide), len, ← added_zero]
    exact ofNat_eq (by omega) (by decide : 0 < 2^64)
  have step : exec (k+4) pc%L.writeRecord s = exec k (if a.equal then pc%L.edited else pc%L.writeRecord_16) a := by
    store_pc L.writeRecord .. L.writeRecord_12
    simp [get_put, a]
  rw [step]
  by_cases erase : emptyLine l
  · rw [ite_eq_left (eq.mpr erase), show added l = [] by simp [added, addition, erase, records]]
    exact ⟨k, a, by omega, rfl, Writes.nil fr, cur, endPtr⟩
  rw [ite_eq_right (mt eq.mp erase)]
  have full : added l = record l := by simp [added, addition, erase, records]
  rw [full] at fits ⊢
  obtain ⟨g, rfl⟩ : ∃ g, k = g+21+8*(body l).length :=
    ⟨k-(21+8*(body l).length), by omega⟩
  obtain ⟨t, run, w⟩ := copy (s := a) g small size fits
    ((fr.reg _ (by decide)).trans num)
    (by simp [a, get_put, get_compared, dst]) (by simp [a, get_put, get_compared, finish])
    (buf.same fr.mem)
  exact ⟨g, t, by omega, run, (w.weaken (by decide)).before fr,
    (w.reg _ (by decide)).trans cur, (w.reg _ (by decide)).trans endPtr⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Store
