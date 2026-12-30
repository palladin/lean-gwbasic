import GWBasic.Proofs.Text.Print.Using.Scale

/-! Single precision uses seven significant digits and double precision uses sixteen. Remove the bias and add the saved count of decimal places. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}
open Spec.MBF (Precision Magnitude decimalDigits)
open Entry (widthCode)
open Entry.Scan.Extended.Format
variable {prec : Precision} {x : Magnitude} {power : Int}


def unbiased (prec : Precision) (power : Int) := power+1-prec.digits

private theorem subtract (e : Int) (a : Int) :
    BitVec.ofInt 64 e - BitVec.ofInt 64 a = BitVec.ofInt 64 (e-a) := by
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

theorem unbias (h : Rounded s prec z power) :
    ∃ t, Frame s t [.X16] ∧ Path 4 textpc%L.usingRounded s textpc%L.shiftField t ∧
      t.get .X16 = .ofInt 64 (unbiased prec power) := by
  let r := s.put .X16 (s.get .X16-134)
  let a := compared r .X15 4
  have fr : Frame s a [.X16] := (Frame.refl.put (by decide)).cmp
  have path := steps% L.usingRounded .. L.usingRounded_8 from s
  have ex : a.get .X16 = .ofInt 64 (128+power-134) := by
    rw [get_compared,show r.get .X16 = s.get .X16-134 by simp [r,get_put],h.exponent,bias]
    exact subtract _ 134
  cases prec with
  | single =>
    rw [ite_eq_left (by simp [compared_eq,get_put,h.code,widthCode])] at path
    refine ⟨a,fr,path.extend (by decide),?_⟩
    rw [ex,unbiased];congr 1;rw [Precision.digits];omega
  | double =>
    rw [ite_eq_right (by simp [compared_eq,get_put,h.code,widthCode])] at path
    refine ⟨_,fr.put (by decide),path.add (.step (textstep%L.usingRounded_12 a)),?_⟩
    rw [get_put,ite_eq_left rfl,ex,show (9:Word) = .ofInt 64 9 from rfl,subtract,unbiased]
    congr 1;rw [Precision.digits];omega

abbrev adjustRegs : List XReg := .X7 :: .X5 :: dropRegs

theorem adjust (h : At n textpc%L.usingRounded s m) (data : Rounded s prec z power)
    (sign : s.get .X23 = Entry.Packed.signWord neg) (short : places ≤ 24)
    (stack : Space m.data sp) (slot : Slot m.data (sp+40) (.ofNat 64 places)) (gas : Nat) :
    let a := units z (unbiased prec power+places)
    ∃ g t u, gas ≤ g ∧ Frame s t adjustRegs ∧ At n textpc%L.renderField t u ∧
      Render t a places neg ∧ a < 10^90 ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+413) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,path,ex⟩ := unbias data
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+409)
  obtain ⟨l,rfl⟩ := splitGas j 2
  obtain ⟨d,hd,kd,ed⟩ := Expression.Calls.one hb (stack.keep kb) .X7 40
    (slot.keep (by decide) kb (by decide)) (l+1)
  let c := a.put .X7 (.ofNat 64 places)
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.shiftField_4 c) l
  let y := c.put .X16 (c.get .X16 + (c.get .X7 <<< 0))
  have f : Frame s y [.X16,.X7] := ((fr.weaken (by decide)).put (by decide)).put (by decide)
  have add : y.get .X16 = .ofInt 64 (unbiased prec power+places) := by
    rw [get_put,ite_eq_left rfl,BitVec.shiftLeft_zero,BitVec.ofInt_add]
    simp [c,get_put,ex]
  have pos : 0 < z := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) data.digits.1
  have small : z ≤ 10^16 := Nat.le_trans data.digits.2
    (Nat.pow_le_pow_right (by decide) (by cases prec <;> decide))
  have val : y.get .X17 = .ofNat 64 z := by rw [f.reg _ (by decide),←data.value];simp
  have range : -80 ≤ unbiased prec power+places ∧ unbiased prec power+places ≤ 68 := by
    have := data.lo
    have := data.hi
    cases prec <;> simp only [unbiased,Precision.digits] <;> omega
  obtain ⟨t,ft,run,final⟩ := shift (places:=places) _ range.1 range.2 pos small val add
    ((f.reg _ (by decide)).trans sign) (by simp [y,c,get_put])
  obtain ⟨r,rfl⟩ := splitGas l 407
  obtain ⟨g,u,low,last,ku,eu⟩ := he.walk run r
  exact ⟨g,t,u,by omega,(f.weaken (by decide)).trans (ft.weaken (by decide)),last,final,
    unitsSmall range.2 small,kb.trans (kd.trans (ke.trans ku)),by rw [eb,ed,ee,eu]⟩

end GWBasic.Proofs.Text.Print.Using
