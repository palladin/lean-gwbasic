import GWBasic.Proofs.Text.Expression.Builtin.Val.Result

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put get_compared compared_ge)
open Kraken.AArch64 (MachineData XReg)
open Spec (Value)
open Interactive.Entry.Reader (chars digit)
open Spec.Parser (unsigned)

variable {s t r : CPU.State} {j p : Nat} {rs : List XReg} {d e : MachineData} {bs tail : List UInt8}
  {b : UInt8} {base acc a : Nat}

/-! Connect the unsigned hexadecimal and octal scan to the GW-BASIC token parser. -/

def tokens (bs : List UInt8) := (chars bs).map fun c => Spec.Token.char c.toUpper

def magnitude (base acc : Nat) (bs : List UInt8) := (unsigned base acc (tokens bs)).1

def fromBase (base acc : Nat) (bs : List UInt8) : Spec.Action Value :=
  if magnitude base acc bs ≥ 65536 then throw (.basic .overflow)
  else pure (.integer (magnitude base acc bs).toInt16)

def decode (base : Nat) (b : UInt8) := Spec.Parser.digit base (.char (Char.ofNat b.toNat).toUpper)

theorem expand (clean : b ≠ 32) :
    magnitude base acc (b::bs) =
      match decode base b with
      | none => acc
      | some a => magnitude base (acc*base+a) bs := by
  have ne : (Char.ofNat b.toNat).toUpper ≠ ' ' :=
    (by decide +kernel : ∀ b : UInt8, b ≠ 32 → (Char.ofNat b.toNat).toUpper ≠ ' ') b clean
  unfold magnitude
  rw [show tokens (b::bs) = Spec.Token.char (Char.ofNat b.toNat).toUpper :: tokens bs from rfl,unsigned]
  unfold decode
  · cases Spec.Parser.digit base (.char (Char.ofNat b.toNat).toUpper) <;> rfl
  · simpa using ne

theorem monotone (basePositive : 1 ≤ base) (bs : List UInt8) (acc : Nat)
    (clean : 32 ∉ bs) : acc ≤ magnitude base acc bs := by
  induction bs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [expand (by intro eq;exact clean (by simp [eq]))]
    split
    · exact Nat.le_refl _
    · have h := Nat.mul_le_mul_left acc basePositive
      rw [Nat.mul_one] at h
      exact Nat.le_trans (by omega) (ih _ (by simp_all))

def header (tail : List UInt8) : Nat × List UInt8 :=
  match tail with
  | [] => (8,[])
  | b::bs =>
    if (Char.ofNat b.toNat).toUpper == 'H' then (16,bs)
    else if (Char.ofNat b.toNat).toUpper == 'O' then (8,bs)
    else (8,b::bs)

theorem source (bs : List UInt8) :
    Spec.Expression.valRadix (chars bs) = fromBase (header bs).1 0 (header bs).2 := by
  have result (base : Nat) (xs : List UInt8) :
      (do
        let (a,_) := unsigned base 0 (tokens xs)
        if a ≥ 65536 then throw (.basic .overflow)
        return Value.integer a.toInt16) = fromBase base 0 xs := by
    unfold fromBase magnitude
    cases unsigned base 0 (tokens xs) with
    | mk a rest => dsimp only;split <;> rfl
  cases bs with
  | nil => rfl
  | cons b bs =>
    unfold Spec.Expression.valRadix header
    rw [show chars (b::bs) = Char.ofNat b.toNat :: chars bs from rfl]
    by_cases h : ((Char.ofNat b.toNat).toUpper == 'H') = true
    · simp only [h,ite_true];exact result 16 bs
    by_cases o : ((Char.ofNat b.toNat).toUpper == 'O') = true
    · simp only [h,o,ite_true];exact result 8 bs
    simp only [h,o];exact result 8 (b :: bs)

/-! All 256 source bytes agree with the assembly digit tests for both supported bases. -/

verify_text L.valueRadix .. L.valueRadix_24
verify_text L.valueRadix_32 .. L.valueSkip
verify_text L.valueBased_4 .. L.basedValueDone_16

def letter (b : UInt8) : Word := (CPU.widen b ||| 32) - 97

def trial (b : UInt8) : Option Word :=
  if 10 ≤ CPU.widen b - 48 then
    if 6 ≤ letter b then none else some (letter b + 10)
  else some (CPU.widen b - 48)

def decimalDigit (base : Nat) (b : UInt8) : Option Nat := do
  let d ← trial b
  if d < BitVec.ofNat 64 base then some d.toNat else none

theorem digits_eq (valid : base = 8 ∨ base = 16) (b : UInt8) :
    decode base b = decimalDigit base b := by
  rcases valid with rfl|rfl <;> revert b <;> decide +kernel

abbrev testRegs : List XReg := [.X0,.X19]

def testPC (b : UInt8) : Int64 := if (trial b).isSome then textpc%L.valueAccumulate else textpc%L.basedValueDone

theorem test (byte : s.get .X0 = CPU.widen b) :
    ∃ t, Path 8 textpc%L.valueBased_4 s (testPC b) t ∧ Frame s t testRegs ∧
      ∀ a, trial b = some a → t.get .X19 = a := by
  have p := steps% L.valueBased_4 .. L.valueBased_12 from s
  simp only [compared_ge,get_put,ite_true,byte,Bool.not_eq_true',decide_eq_false_iff_not] at p
  by_cases num : 10 ≤ CPU.widen b - 48
  · rw [ite_eq_right (fun ne => ne num)] at p
    have q := extendStep (extendStep (extendStep (extendStep p (textstep%L.valueBased_16 _))
      (textstep%L.valueBased_20 _)) (textstep%L.valueBased_24 _)) (textstep%L.valueBased_28 _)
    simp only [compared_ge,get_put,get_compared,reduceCtorEq,ite_false,ite_true,byte,decide_eq_true_iff] at q
    rw [←show letter b = (CPU.widen b ||| 32) - 97 from rfl] at q
    by_cases high : 6 ≤ letter b
    · rw [ite_eq_left high] at q
      simp only [testPC,trial,ite_eq_left num,ite_eq_left high]
      refine ⟨_,q.extend (by decide),?_,?_⟩
      · keep_registers
      · intro a h;cases h
    · rw [ite_eq_right high] at q
      have z := extendStep q (textstep%L.valueBased_32 _)
      simp only [testPC,trial,ite_eq_left num,ite_eq_right high]
      refine ⟨_,z,?_,?_⟩
      · keep_registers
      · intro a h;cases h;simp [get_put,get_compared]
  · rw [ite_eq_left num] at p
    simp only [testPC,trial,ite_eq_right num]
    refine ⟨_,p.extend (by decide),?_,?_⟩
    · keep_registers
    · intro a h;cases h;simp [get_compared,get_put]

/-! Compare an accepted digit to the actual base before allowing the multiply-add. -/

def digitPC (base : Nat) (b : UInt8) : Int64 :=
  if (decode base b).isSome then textpc%L.valueAccumulate_8 else textpc%L.basedValueDone

theorem check (val : s.get .X0 = CPU.widen b) (radix : s.get .X8 = BitVec.ofNat 64 base)
    (valid : base = 8 ∨ base = 16) :
    ∃ t, Path 10 textpc%L.valueBased_4 s (digitPC base b) t ∧ Frame s t testRegs ∧
      ∀ a, decode base b = some a → t.get .X19 = BitVec.ofNat 64 a ∧ a < base := by
  obtain ⟨q,path,fq,one⟩ := test val
  unfold testPC at path
  unfold digitPC
  rw [digits_eq valid b]
  cases eq : trial b with
  | none =>
    rw [eq] at path
    simp [decimalDigit,eq]
    exact ⟨q,path.extend (by decide),fq⟩
  | some d =>
    have byte := one d eq
    rw [eq,ite_eq_left (by rfl)] at path
    have first := extendStep (extendStep path (textstep%L.valueAccumulate _))
      (textstep%L.valueAccumulate_4 _)
    have tag : q.get .X8 = .ofNat 64 base := (fq.reg _ (by decide)).trans radix
    simp only [compared_ge,tag,BitVec.shiftLeft_zero,byte,decide_eq_true_iff] at first
    have result : decimalDigit base b = if d < BitVec.ofNat 64 base then some d.toNat else none := by
      unfold decimalDigit;rw [eq];rfl
    by_cases small : d < BitVec.ofNat 64 base
    · rw [ite_eq_right (show ¬BitVec.ofNat 64 base ≤ d by rw [BitVec.le_def];rw [BitVec.lt_def] at small;omega)] at first
      rw [result,ite_eq_left small,ite_eq_left (by rfl)]
      refine ⟨_,first,fq.cmp,?_⟩
      intro a mem
      cases mem
      rw [get_compared,byte,BitVec.ofNat_toNat]
      rw [BitVec.lt_def,BitVec.toNat_ofNat] at small
      exact ⟨rfl,by omega⟩
    · rw [ite_eq_left (show BitVec.ofNat 64 base ≤ d by rw [BitVec.le_def];rw [BitVec.lt_def] at small;omega)] at first
      rw [result,ite_eq_right small,ite_eq_right (by decide)]
      exact ⟨_,first,fq.cmp,fun _ e => nomatch e⟩

structure Acc (s : CPU.State) (base acc : Nat) : Prop where
  valid : base = 8 ∨ base = 16
  radix : s.get .X8 = BitVec.ofNat 64 base
  fit : acc < 65536
  num : s.get .X17 = BitVec.ofNat 64 acc
  tag : s.get .X15 = 2
  sign : s.get .X23 = 0

theorem Acc.keep (h : Acc s base acc) (fr : Frame s t rs)
    (same : ∀ r ∈ [XReg.X8,.X17,.X15,.X23], r ∉ rs := by decide) : Acc t base acc :=
  ⟨h.valid,(fr.reg _ (same _ (by decide))).trans h.radix,h.fit,
    (fr.reg _ (same _ (by decide))).trans h.num,(fr.reg _ (same _ (by decide))).trans h.tag,
    (fr.reg _ (same _ (by decide))).trans h.sign⟩

structure Remaining (s : CPU.State) (j : Nat) (bs : List UInt8) : Prop where
  bound : j + bs.length ≤ 255
  data : bytesAt s j (bs ++ [0])
  index : s.get .X2 = BitVec.ofNat 64 j
  noSpace : 32 ∉ bs

theorem Remaining.keep (h : Remaining s j bs) (fr : Frame s t rs)
    (same : XReg.X2 ∉ rs := by decide) : Remaining t j bs :=
  ⟨h.bound,h.data.same fr.mem,(fr.reg _ same).trans h.index,h.noSpace⟩

theorem Remaining.first (h : Remaining s j bs) : s.read (.ofNat 64 j) = bs.headD 0 := by
  have data := h.data
  cases bs <;> exact (bytesAt.cons.mp data).1

end GWBasic.Proofs.Text.Expression.Builtin.Val
