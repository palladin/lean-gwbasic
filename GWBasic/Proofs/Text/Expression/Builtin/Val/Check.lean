import GWBasic.Proofs.Text.Expression.Builtin.Val.Digit

/-! Compare an accepted digit to the actual base before allowing the multiply-add. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}

open Spec.Parser (unsigned)
variable {base acc a : Nat}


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
