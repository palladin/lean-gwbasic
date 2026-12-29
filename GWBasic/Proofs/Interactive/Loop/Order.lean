import GWBasic.Proofs.Interactive.Comparison.Run

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Token Value)
open Spec.MBF Packed
open Arithmetic.Comparison

variable {x : Token}

def raw : Value → Magnitude
  | .integer n => ⟨n.toInt.natAbs,0⟩
  | v => magnitude v

theorem rawBound (v : Value) : Bounded (raw v) := by
  cases v with
  | integer => exact ⟨Int.le_refl _,by change (0 : Int) ≤ 255; decide⟩
  | single f => exact bounded (storable_unpack .single _ f.bits.toNat_lt)
  | double f => exact bounded (storable_unpack .double _ f.bits.toNat_lt)

private theorem roundtrip {x : Magnitude} (valid : Storable .single x) (aligned : x.m % 256 = 0)
    (neg : Bool) : magnitude (pack .single neg x) = x := by
  rcases valid with rfl | ⟨ok,pos,hi⟩
  · cases neg <;> rfl
  have nz := ok.nonzero
  simp [Normal,Precision.width] at ok
  have read : unpack .single
      ((x.e.toNat * 16777216 + (if neg then 8388608 else 0) + x.m/256 % 8388608) % 4294967296) = x := by
    cases neg <;> simp [unpack,Precision.width] <;> split
    all_goals first | omega | cases x; simp at *; omega
  have ne : ¬x.e ≤ 0 := by omega
  simp [pack,Precision.width,nz,ne,magnitude,read]

private theorem promoteInt (z : Int16) :
    magnitude (promote .single (.integer z)) = fromNat .single z.toInt.natAbs := by
  have eq : promote .single (.integer z) = pack .single (z < 0) (fromNat .single z.toInt.natAbs) := rfl
  rw [eq]
  obtain ⟨valid,aligned,_⟩ := Conversion.fromSmall .single (Conversion.intBound z)
  exact roundtrip valid aligned _

def cmp (a b : Magnitude) := (compare a.e b.e).then (compare a.m b.m)

private theorem increasing {a b : Nat} (lt : a < b) (hi : b ≤ 32768) :
    cmp (fromNat .single a) (fromNat .single b) = .lt := by
  have nz : b ≠ 0 := by omega
  have small := (Nat.log2_lt nz (k := 16)).mpr (by omega)
  by_cases zero : a = 0
  · subst a
    have e : (fromNat .single 0).e < (fromNat .single b).e := by simp [fromNat,nz]; omega
    rw [cmp,Int.compare_eq_lt.mpr e]; rfl
  have mono : a.log2 ≤ b.log2 := by
    have bound := (Nat.log2_lt nz (k := b.log2+1)).mp (by omega)
    exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (by omega : a < 2^(b.log2+1)))
  rcases Nat.lt_or_eq_of_le mono with strict | same
  · have e : (fromNat .single a).e < (fromNat .single b).e := by simp [fromNat,zero,nz]; omega
    rw [cmp,Int.compare_eq_lt.mpr e]; rfl
  have e : (fromNat .single a).e = (fromNat .single b).e := by simp [fromNat,zero,nz,same]
  have mant : (fromNat .single a).m < (fromNat .single b).m := by
    simp only [fromNat,beq_iff_eq,ite_eq_right zero,ite_eq_right nz,same,Precision.width,
      show b.log2+1-24 = 0 by omega,Nat.shiftRight_zero,Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by decide))) (by decide)
  simp [cmp,e,Nat.compare_eq_lt.mpr mant]

private theorem cmpNat {a b : Nat} (lo : a ≤ 32768) (hi : b ≤ 32768) :
    cmp (fromNat .single a) (fromNat .single b) = compare a b := by
  rcases Nat.lt_trichotomy a b with lt | rfl | gt
  · exact (increasing lt hi).trans (Nat.compare_eq_lt.mpr lt).symm
  · simp [cmp]
  have less := increasing gt lo
  rw [Nat.compare_eq_gt.mpr gt]
  unfold cmp at *
  have swapInt (x y : Int) : compare x y = (compare y x).swap := by
    rcases Int.lt_trichotomy x y with h|rfl|h
    · rw [Int.compare_eq_lt.mpr h,Int.compare_eq_gt.mpr h]; rfl
    · simp
    rw [Int.compare_eq_lt.mpr h,Int.compare_eq_gt.mpr h]; rfl
  have swapNat (x y : Nat) : compare x y = (compare y x).swap := by
    rcases Nat.lt_trichotomy x y with h|rfl|h
    · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_gt.mpr h]; rfl
    · simp
    rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_gt.mpr h]; rfl
  rw [swapInt,swapNat]
  generalize compare (fromNat .single b).e (fromNat .single a).e = x at *
  generalize compare (fromNat .single b).m (fromNat .single a).m = y at *
  cases x <;> cases y <;> first | rfl | contradiction

def rawOrder (v w : Value) :=
  if v.negative != w.negative then (if v.negative then Ordering.lt else .gt)
  else if v.negative then (cmp (raw v) (raw w)).swap else cmp (raw v) (raw w)

/-- The loop path compares integers as signed magnitudes without
promoting them to MBF. Promotion preserves their exact order. -/
theorem order (v w : Value) (same : v.kind = w.kind) : rawOrder v w = Spec.order v w := by
  cases v <;> cases w <;> try contradiction
  · rename_i a b
    unfold rawOrder Spec.order
    change _ = if _ then _ else
      if _ then (cmp (magnitude (promote .single (.integer a)))
        (magnitude (promote .single (.integer b)))).swap
      else cmp (magnitude (promote .single (.integer a))) (magnitude (promote .single (.integer b)))
    rw [promoteInt,promoteInt,cmpNat (Conversion.intBound a) (Conversion.intBound b)]
    simp [raw,cmp]
  all_goals rfl

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
