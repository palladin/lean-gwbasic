import GWBasic.Proofs.Interactive.Packed.Code

/-! The last two bytes of a packed value. For integers these are the
entire payload. For MBF they are the signed high byte and exponent. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {a gas : Nat} {s t : CPU.State}

def store (s : CPU.State) (r : XReg) :=
  let addr := mask (s.get .X19)
  ((s.put .X27 addr).write addr (CPU.byte (s.get r))).put .X19 (s.get .X19 + 1)

theorem store_byte (pos : s.get .X19 = .ofNat 64 a) (fits : a < 65536) (r : XReg) :
    Writes s (store s r) a [CPU.byte (s.get r)] [.X19, .X27] ∧
      (store s r).get .X19 = .ofNat 64 (a+1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [store, pos, small_mask fits]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [store, get_put, get_write, Ne.symm hq.1, Ne.symm hq.2]
  · simp [store, get_put, pos, BitVec.ofNat_add]

private theorem store17 (s : CPU.State) (gas : Nat) :
    exec (gas+3) pc%L.writePair s = exec gas pc%L.writePair_12 (store s .X17) := by
  scan_pc L.writePair .. L.writePair_8
  simp [get_put, get_write, store]

private theorem store14 (s : CPU.State) (gas : Nat) :
    exec (gas+3) pc%L.writePair_12 s = exec gas pc%L.writePair_24 (store s .X14) := by
  scan_pc L.writePair_12 .. L.writePair_20
  simp [get_put, get_write, store]

theorem write_pair (s : CPU.State) (gas : Nat) :
    let t := store (store s .X17) .X14
    exec (gas+7) pc%L.writePair s = exec gas (CPU.returnPC t .X30) t := by
  rw [store17, store14, more (step%L.writePair_24 _)]

theorem pair (pos : s.get .X19 = .ofNat 64 a) (fits : a+2 ≤ 65536) (gas : Nat) :
    ∃ t, Writes s t a [CPU.byte (s.get .X17), CPU.byte (s.get .X14)] [.X19, .X27] ∧
      t.get .X19 = .ofNat 64 (a+2) ∧ exec (gas+7) pc%L.writePair s = exec gas (CPU.returnPC s .X30) t := by
  obtain ⟨first, next⟩ := store_byte pos (by omega) .X17
  obtain ⟨second, last⟩ := store_byte next (by omega) .X14
  rw [first.reg .X14 (by decide)] at second
  have written := first.join second
  refine ⟨_, written, last, ?_⟩
  rw [write_pair, written.ret]

theorem byte_nat (w : Word) : CPU.byte w = w.toNat.toUInt8 := by
  apply UInt8.toNat_inj.mp
  change (BitVec.setWidth 8 w).toNat = _
  simp

theorem bytes_two (x : Word) :
    [CPU.byte x, CPU.byte (x / 256)] = littleEndian x.toNat 2 := by
  rw [byte_nat, byte_nat, BitVec.toNat_udiv]
  change [x.toNat.toUInt8, (x.toNat / 256).toUInt8] =
    [(x.toNat >>> 0).toUInt8, (x.toNat >>> 8).toUInt8]
  rw [Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]

def clobbered : List XReg := [.X0, .X14, .X17, .X19, .X20, .X21, .X27]

theorem write_integer (pos : s.get .X19 = .ofNat 64 a) (fits : a+2 ≤ 65536)
    (code : s.get .X15 = 2) (sign : s.get .X23 = 0) (gas : Nat) :
    ∃ t, Writes s t a (littleEndian (s.get .X17).toNat 2) clobbered ∧
      t.get .X19 = .ofNat 64 (a+2) ∧ exec (gas+13+prefixCost) pc%L.writePacked s = exec gas (CPU.returnPC s .X30) t := by
  rw [beginInteger _ code]
  scan_pc L.writeInt16 .. L.writeInt16_4
  rw [ite_eq_left (by simp [compared_eq, get_compared, get_put, sign]), more (step%L.int16Bytes _)]
  let v := compared (compared (s.put .X0 256) .X15 2) .X23 0
  let u := v.put .X14 (v.get .X17 / v.get .X0)
  have fr : Frame s u [.X0, .X14] :=
    (Frame.refl.put (by decide)).cmp.cmp.put (by decide)
  obtain ⟨t, written, last, run⟩ := pair ((fr.reg _ (by decide)).trans pos) fits gas
  have high : u.get .X14 = s.get .X17 / 256 := by
    simp [u, v, get_put, get_compared]
  have low : u.get .X17 = s.get .X17 := by simp [u, v, get_put, get_compared]
  rw [high, low, bytes_two] at written
  rw [fr.ret] at run
  exact ⟨t, (written.weaken (by decide)).before (fr.weaken (by decide)), last, run⟩

end Packed
end_images

/- Of 86 steps at emitLiteral, the call and return use six.
The text quotation spends three more checking for a VAL return. -/
abbrev Packed.payloadCost : Nat := 80
abbrev Scan.Extended.Packed.payloadCost : Nat := 77

end GWBasic.Proofs.Interactive.Entry
