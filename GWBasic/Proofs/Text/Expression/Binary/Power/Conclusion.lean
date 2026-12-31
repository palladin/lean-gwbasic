import GWBasic.Proofs.Text.Expression.Binary.Power.Inverse
import GWBasic.Proofs.Interactive.Packed.Scalar
import GWBasic.Proofs.Interactive.Conversion.Storage
import GWBasic.Proofs.Interactive.Addition.Result

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put get_compared compared_lt)
open Kraken.AArch64 (XReg)

variable {x : Binary} {a b m : Nat} {s t : CPU.State} {pc dst : Int64} {cost : Nat} {u : Word}
  {rs : List XReg}

/-! Restore the single-precision tag and apply the reciprocal exactly for negative exponents. -/

section
open Interactive.Entry.Packed (signWord)

abbrev restoreRegs : List XReg := .X15 :: Reciprocal.inverseRegs

theorem restore (hx : Fits (2^40) x) (h : Acc s x) {neg : Bool} (flag : s.get .X3 = signWord neg) :
    let ans := if neg then reciprocal x else x
    ∃ t, Frame s t restoreRegs ∧ Acc t ans ∧ Fits (2^40+1) ans ∧ t.get .X15 = 4 ∧
      Path 587 textpc%L.powerReady_8 s textpc%L.powerScale t := by
  have p := steps% L.powerReady_8 .. L.powerReady_12 from s
  have fr : Frame s (s.put .X15 4) [.X15] := by keep_registers
  simp only [get_put,reduceCtorEq,ite_false,flag] at p
  cases neg
  · exact ⟨_,fr.weaken (by decide),h.frame fr,hx.mono (by decide),by simp [get_put],
      p.extend (by decide)⟩
  · obtain ⟨t,ft,ans,q⟩ := Reciprocal.inverse hx (h.frame fr)
    refine ⟨t,(fr.weaken (by decide)).trans (ft.weaken (by decide)),ans,hx.reciprocal,?_,p.add q⟩
    rw [ft.reg _ (by decide)];simp [get_put]

end

/-! The two truncation shifts always leave a normalized 24-bit single with an empty rounding byte. -/

section
open Spec.MBF (Magnitude largest)

variable {neg : Bool}

def scaled (x : Binary) : Magnitude :=
  let extra := if x.e < 23 then 1 else 0
  ⟨(x.m >>> (40+extra)) <<< (8+extra), x.e+129⟩

theorem aligned (h : Normal x) :
    2^31 ≤ (scaled x).m ∧ (scaled x).m < 2^32 ∧ (scaled x).m % 256 = 0 := by
  obtain ⟨lo,hi⟩ := h
  unfold scaled
  split <;> simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq] <;> omega

theorem exactRound (h : Normal x) :
    (scaled x).rounded .single true = scaled x := by
  obtain ⟨_,hi,zero⟩ := aligned h
  have stop : ¬ (scaled x).m / 256 ≥ 2^24 := by omega
  have eq : (scaled x).m / 256 * 256 = (scaled x).m := by omega
  simp [Magnitude.rounded,zero,Spec.MBF.Precision.width,stop,eq]

theorem single (h : Normal x) (neg : Bool) :
    toSingle neg x =
      if x.e + 129 < 1 then .ok (.zero .single)
      else if x.e + 129 < 256 then .ok (Spec.MBF.pack .single neg (scaled x))
      else .overflow (.ok (largest .single false)) := by
  change (do
    let (result, overflow) := Spec.MBF.finish .single neg (scaled x)
    if overflow then return ← Evaluation.overflow (.ok (largest .single false))
    return result : Evaluation Value) = _
  rw [Spec.MBF.finish,exactRound h]
  have e : (scaled x).e = x.e + 129 := rfl
  by_cases lo : x.e + 129 < 1
  · rw [ite_eq_right (by omega : ¬ (scaled x).e > 255),ite_eq_left lo]
    have z : Spec.MBF.pack .single neg (scaled x) = .zero .single := by
      simp [Spec.MBF.pack,show (scaled x).e ≤ 0 by omega]
      rfl
    rw [z];rfl
  rw [ite_eq_right lo]
  by_cases hi : x.e + 129 < 256
  · rw [ite_eq_right (by omega : ¬ (scaled x).e > 255),ite_eq_left hi];rfl
  rw [ite_eq_left (by omega : (scaled x).e > 255),ite_eq_right hi];rfl

end

/-! Check the precision switch and both pairs of physical shift instructions. -/

section
open Interactive.Entry.Packed (Holds signWord Storable)

variable {neg : Bool}

theorem signed (hx : Fits (2^40+1) x) : (exp x).toInt = x.e := by
  obtain ⟨_,lo,hi⟩ := hx
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem truncate (hx : Fits (2^40+1) x) (h : Acc s x) (tag : s.get .X15 = 4)
    (expo : s.get .X14 = .ofInt 64 (x.e+129)) (sign : s.get .X23 = signWord neg)
    (lo : 1 ≤ x.e + 129) (hi : x.e + 129 < 256) :
    ∃ t, Frame s t [.X17] ∧ Holds t (Spec.MBF.pack .single neg (scaled x)) ∧
      Path 5 textpc%L.powerFits s textpc%L.atomReady t := by
  have p := steps% L.powerFits .. L.powerFits_4 from s
  simp only [compared_lt,h.e,signed hx,show (23:Word).toInt = 23 from rfl,
    Bool.not_eq_true',decide_eq_false_iff_not] at p
  obtain ⟨ml,mh,z⟩ := aligned hx.normal
  have ok : Storable .single (scaled x) :=
    .inr ⟨⟨ml,mh⟩,lo,show x.e+129 ≤ 255 by omega⟩
  suffices ∃ t, Frame s t [.X17] ∧ (t.get .X17).toNat = (scaled x).m ∧
      Path 5 textpc%L.powerFits s textpc%L.atomReady t by
    obtain ⟨t,fr,m,q⟩ := this
    exact ⟨t,fr,Entry.Conversion.packHolds
      ⟨(fr.reg _ (by decide)).trans tag,(fr.reg _ (by decide)).trans expo,m⟩
      ok z (by omega) ((fr.reg _ (by decide)).trans sign),q⟩
  by_cases small : x.e < 23
  · rw [ite_eq_right (fun k => k small)] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.powerFits_8 _)) (textstep%L.powerFits_12 _)) (textstep%L.powerFits_16 _)
    refine ⟨_,?_,?_,q⟩
    · keep_registers
    simp only [get_put,get_compared,ite_true,h.m,BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight,hx.normal.word]
    rw [Nat.mod_eq_of_lt (by unfold scaled at mh;rw [ite_eq_left small] at mh;exact Nat.lt_trans mh (by decide))]
    unfold scaled;rw [ite_eq_left small]
  · rw [ite_eq_left small] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.scaleFull _)) (textstep%L.scaleFull_4 _)) (textstep%L.scaleFull_8 _)
    refine ⟨_,?_,?_,q⟩
    · keep_registers
    simp only [get_put,get_compared,ite_true,h.m,BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight,hx.normal.word]
    rw [Nat.mod_eq_of_lt (by unfold scaled at mh;rw [ite_eq_right small] at mh;exact Nat.lt_trans mh (by decide))]
    unfold scaled;rw [ite_eq_right small]

end

/-! The five common exits of a power operation, before any warning or error is emitted. -/

open Spec.MBF (largest)
open Interactive.Entry.Packed (Holds signWord)
open Interactive.Entry.Arithmetic (regs)

variable {ans : Evaluation Value}

inductive Exit : Int64 → CPU.State → Evaluation Value → Prop where
  | ok {z val} (h : Holds z val) : Exit textpc%L.atomReady z (.ok val)
  | zero {z : CPU.State} (tag : z.get .X15 = 4) : Exit textpc%L.sumZero z (.ok (.zero .single))
  | warn {z : CPU.State} {sg} (tag : z.get .X15 = 4) (sign : z.get .X23 = signWord sg) :
      Exit textpc%L.powerOverflow z (.overflow (.ok (largest .single sg)))
  | divide {z : CPU.State} (tag : z.get .X15 = 4) (sign : z.get .X3 = 0) :
      Exit textpc%L.divideByZero z (Spec.divZero .single false)
  | illegal {z} : Exit textpc%L.illegal z (.error .illegal)

def Concludes (cost : Nat) (pc : Int64) (s : CPU.State) (ans : Evaluation Value) : Prop :=
  ∃ dst t, Frame s t regs ∧ Path cost pc s dst t ∧ Exit dst t ans

theorem Concludes.before {total : Nat} (h : Concludes a dst t ans)
    (fr : Frame s t rs) (p : Path b pc s dst t) (bound : b+a ≤ total)
    (sub : rs ⊆ regs := by decide) : Concludes total pc s ans := by
  obtain ⟨endPC,u,ft,q,final⟩ := h
  exact ⟨_,_,(fr.weaken sub).trans ft,(p.add q).extend bound,final⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
