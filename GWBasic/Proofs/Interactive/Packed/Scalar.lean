import GWBasic.Proofs.Interactive.Display.Trace
import GWBasic.Proofs.Interactive.Store.Find
import GWBasic.Proofs.Interactive.Packed.Encoding

/-! The shared representation used for scalar variables, literals
and expression results. The exponent register is unused for integers. -/

namespace GWBasic.Proofs.Interactive.Entry.Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value)
open Spec.MBF (Precision Magnitude unpack sign)

def bytes : NumericType → Nat
  | .integer => 2
  | .single => 4
  | .double => 8

def width (k : NumericType) : Word := .ofNat 64 (bytes k)

def signWord (negative : Bool) : Word := if negative then 1 else 0

def Holds (s : CPU.State) (v : Value) : Prop :=
  s.get .X23 = signWord v.negative ∧
  match v with
  | .integer n => s.get .X15 = 2 ∧ (s.get .X17).toNat = n.toInt.natAbs
  | .single f => Number .single (unpack .single f.bits.toNat) s
  | .double f => Number .double (unpack .double f.bits.toNat) s

variable {s t : CPU.State} {i k gas reserve n : Nat} {v : Value} {p : Precision}
theorem Holds.frame {rs} (h : Holds s v) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X23,.X15,.X14,.X17], r ∉ rs := by decide) : Holds t v := by
  refine ⟨(fr.reg _ (keep _ (by decide))).trans h.1, ?_⟩
  have rest := h.2
  cases v with
  | integer n =>
    exact ⟨(fr.reg _ (keep _ (by decide))).trans rest.1,
      by rw [fr.reg _ (keep _ (by decide))]; exact rest.2⟩
  | single | double =>
    exact Number.frame rest fr (fun r hr => keep r (List.mem_cons_of_mem _ hr))

theorem Holds.width_eq (h : Holds s v) : s.get .X15 = width v.kind := by
  have val := h.2
  cases v with
  | integer => exact val.1
  | single | double => exact Number.code val

theorem size (v : Value) : (valueBytes v).length = bytes v.kind := by
  cases v <;> simp [valueBytes, littleEndian, bytes, Value.kind]

theorem size_le (k : NumericType) : 2 ≤ bytes k ∧ bytes k ≤ 8 := by cases k <;> decide

theorem storable_unpack (p : Precision) (bits : Nat) (lt : bits < 2^(p.width+8)) :
    Storable p (unpack p bits) := by
  rw [unpack]
  dsimp only
  split
  · exact .inl rfl
  · rename_i nz
    right
    cases p <;> simp [Normal, Precision.width] at lt nz ⊢ <;> omega

theorem int16 (n : Int16) :
    n.toInt = if n.toUInt16.toNat < 32768 then (n.toUInt16.toNat : Int)
      else (n.toUInt16.toNat : Int) - 65536 := by
  change (if 2*n.toUInt16.toNat < 65536 then (n.toUInt16.toNat : Int)
      else (n.toUInt16.toNat : Int) - 65536) = _
  split <;> split <;> omega

theorem unsigned16 (n : Int16) (small : n.toUInt16.toNat < 32768) :
    n.toInt.natAbs = n.toUInt16.toNat := by rw [int16, ite_eq_left small]; rfl

theorem widen_nat (b : UInt8) : CPU.widen b = .ofNat 64 b.toNat := by
  have := b.toNat_lt
  rw [← BitVec.toNat_inj, Reader.wide, BitVec.toNat_ofNat]; omega

abbrev decodeRegs : List XReg := [.X0,.X14,.X17,.X20,.X21,.X22,.X23,.X27]
abbrev loadRegs : List XReg := .X19 :: decodeRegs

end GWBasic.Proofs.Interactive.Entry.Packed

namespace GWBasic.Proofs.Interactive.Entry

namespace Scan.Extended.Packed
export GWBasic.Proofs.Interactive.Entry.Packed
  (bytes width signWord Holds size size_le storable_unpack int16 unsigned16 widen_nat decodeRegs loadRegs)
end Scan.Extended.Packed

numeric_images
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
variable {s : CPU.State} {i k : Nat}

verify_pc L.readPacked .. L.readPacked_24

theorem readStart {b : UInt8}
    (len : s.get .X15 = .ofNat 64 (k+1)) (pos : s.get .X19 = .ofNat 64 i)
    (fits : i+k < 65536) (high : s.read (.ofNat 64 (i+k)) = b) (gas : Nat) :
    ∃ t, segment (gas+7) pc%L.readPacked s = segment gas (if k = 1 then pc%L.readInt16 else pc%L.readPacked_28) t ∧
      Frame s t loadRegs ∧ t.get .X23 = 0 ∧ t.get .X19 = .ofNat 64 (i+(k+1)) ∧
      t.get .X20 = .ofNat 64 (i+k) ∧ t.get .X14 = CPU.widen b := by
  have addr : s.get .X19 + s.get .X15 = .ofNat 64 (i+(k+1)) := by
    rw [pos, len, BitVec.ofNat_add i (k+1)]
  have last : BitVec.ofNat 64 (i+(k+1)) - 1 = .ofNat 64 (i+k) := by
    rw [← Nat.add_assoc, BitVec.ofNat_add (i+k) 1]; exact BitVec.add_sub_cancel _ _
  have mid : ∃ a : CPU.State, segment (gas+7) pc%L.readPacked s = segment (gas+4) pc%L.readPacked_12 a ∧
      Frame s a loadRegs ∧ a.get .X23 = 0 ∧ a.get .X19 = .ofNat 64 (i+(k+1)) ∧
      a.get .X20 = .ofNat 64 (i+k) := by
    scan_segment L.readPacked .. L.readPacked_8
    rw [BitVec.shiftLeft_zero]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · keep_registers
    all_goals simp only [get_put, ite_true, show XReg.X23 ≠ .X19 by decide,
      show XReg.X19 ≠ .X23 by decide, show XReg.X20 ≠ .X23 by decide, show XReg.X20 ≠ .X19 by decide,
      show XReg.X23 ≠ .X15 by decide, ite_false, addr, last]
  obtain ⟨a, pre, fr, sign, off, prev⟩ := mid
  have byte : a.read (.ofNat 64 (i+k)) = b := by rw [CPU.State.read, fr.mem]; exact high
  have test : (a.get .X15 == 2) = true ↔ k = 1 := by
    rw [fr.reg _ (by decide), len, beq_iff_eq, show (2 : Word) = .ofNat 64 2 from rfl, Store.ofNat_eq (by omega) (by decide : 2 < 2^64)]
    omega
  rw [pre]
  scan_segment L.readPacked_12 .. L.readPacked_24
  simp only [get_put, read_put, compared_eq, prev, small_mask fits, byte, ite_true,
    show XReg.X14 ≠ .X15 by decide, show XReg.X27 ≠ .X15 by decide, ite_false, test]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((fr.put (by decide)).put (by decide)).cmp
  all_goals simp [get_compared, get_put, sign, off, prev]

end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
