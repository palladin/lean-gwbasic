import GWBasic.Proofs.Text.Print.Using.Convert

/-! Nonzero values take the rounding branch of the formatter. Zero goes straight to the field loop with an empty scale. -/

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

open Entry.Packed (Number Holds Storable Normal)
open Entry.Scan.Extended.Conversion (intBound fromLow fromSmall)


abbrev floatRegs : List XReg := .X28 :: .X3 :: .X7 :: scaleRegs

theorem nonzero (regs : Number prec x s) (norm : Normal prec x.m) (pos : 0 < x.e) (hi : x.e ≤ 255) :
    ∃ t, Path 2038 textpc%L.usingFloat s textpc%L.usingRounded t ∧ Frame s t floatRegs ∧
      Rounded t prec (decimalDigits prec x).1 (decimalDigits prec x).2 := by
  have onX : s.get .X17 ≠ 0 := by
    intro eq
    exact norm.nonzero (by rw [←regs.mantissa,eq];rfl)
  let r := s.put .X7 2
  let a := compared ((r.put .X28 (r.get .X30)).put .X3 1) .X14 0
  have fr : Frame s a [.X7,.X28,.X3] := by unfold a r;keep_registers
  have fmt := regs.frame fr
  have onE : a.get .X14 ≠ 0 := by
    have := exponent_nat fmt (by omega) hi
    intro eq
    rw [eq,show (0:Word).toNat = 0 by rfl] at this;omega
  have start := Path.step (textstep%L.usingFloat s)
  rw [ite_eq_right (mt beq_iff_eq.mp onX)] at start
  have call := steps% L.usingFloat_4 .. L.usingFloat_8 from s
  have pre := steps% L.format .. L.format_12 from r
  rw [ite_eq_right (show ¬a.equal = true by rw [compared_eq,beq_iff_eq];exact onE)] at pre
  obtain ⟨t,path,ft,result⟩ := scale fmt norm pos hi (by simp [a,r,get_compared,get_put])
  exact ⟨t,((start.add call).add pre).add path,(fr.weaken (by decide)).trans (ft.weaken (by decide)),result⟩

theorem decimalZero (prec : Precision) (places : Nat) :
    decimal prec ⟨0,0⟩ places = 0 := by
  have eq : (decimalDigits prec ⟨0,0⟩).1 = 0 := by cases prec <;> decide +kernel
  simp only [decimal,eq,unitsZero]

abbrev zeroRegs : List XReg := [.X5,.X7,.X16]

theorem zero (h : At n textpc%L.usingFloat s m) (off : s.get .X17 = 0)
    (sign : s.get .X23 = Entry.Packed.signWord neg) (stack : Space m.data sp)
    (slot : Slot m.data (sp+40) (.ofNat 64 places)) (gas : Nat) :
    ∃ t u, Frame s t zeroRegs ∧ At n textpc%L.renderField t u ∧ Render t 0 places neg ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.usingFloat _) (gas+3)
  rw [ite_eq_left (beq_iff_eq.mpr off)] at hb
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.usingZero _) (gas+2)
  obtain ⟨d,hd,kd,ed⟩ := hc.step (textstep%L.usingZero_4 _) (gas+1)
  have keep := kb.trans (kc.trans kd)
  obtain ⟨u,last,ku,eu⟩ := Expression.Calls.one hd (stack.keep keep) .X7 40
    (slot.keep (by decide) keep (by decide)) gas
  let t := ((s.put .X16 0).put .X5 10).put .X7 (.ofNat 64 places)
  have ft : Frame s t zeroRegs := by unfold t;keep_registers
  exact ⟨t,u,ft,last,⟨⟨0,0,by decide,by decide,fun _ => rfl,(ft.reg _ (by decide)).trans off,
    by simp [t,get_put],rfl⟩,(ft.reg _ (by decide)).trans sign,by simp [t,get_put],by simp [t,get_put]⟩,
    keep.trans ku,by rw [eb,ec,ed,eu]⟩

end GWBasic.Proofs.Text.Print.Using
