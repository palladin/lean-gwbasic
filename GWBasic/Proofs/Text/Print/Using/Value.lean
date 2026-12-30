import GWBasic.Proofs.Text.Print.Using.Float

/-! Starting at the type check for a numeric item, build the exact string from fixedField and preserve all caller data below the scratch region. -/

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


theorem scaleValue (h : At n textpc%L.usingFloat s m) (src : Source s v)
    (short : places ≤ 24) (stack : Space m.data sp) (slot : Slot m.data (sp+40) (.ofNat 64 places))
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n textpc%L.renderField t u ∧
      Render t (amount v places) places v.negative ∧ amount v places < 10^90 ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2451) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨prec,x,regs,ok,eq⟩ := src.number
  rw [eq]
  rcases ok with rfl | ⟨norm,pos,hi⟩
  · have off : s.get .X17 = 0 := by rw [←BitVec.toNat_inj,regs.mantissa];rfl
    obtain ⟨t,u,ft,last,ready,k,run⟩ := zero h off src.sign stack slot (gas+2447)
    rw [decimalZero]
    exact ⟨_,t,u,by omega,Scratch.frame ft,last,ready,by decide,k,run⟩
  obtain ⟨a,path,fr,data⟩ := nonzero regs norm pos hi
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+413)
  obtain ⟨l,rfl⟩ := splitGas j 413
  obtain ⟨g,t,u,le,ft,last,ready,small,ku,eu⟩ := adjust hb data
    ((fr.reg _ (by decide)).trans src.sign) short (stack.keep kb) (slot.keep (by decide) kb (by decide)) l
  exact ⟨g,t,u,by omega,(Scratch.frame fr).trans (Scratch.frame ft),last,ready,small,kb.trans ku,eb.trans eu⟩

theorem renderValue (h : At n textpc%L.usingItem_12 s m) (val : Holds s v)
    (short : places ≤ 24) (limit : width ≤ 24) (stack : Space m.data sp)
    (frac : Slot m.data (sp+40) (.ofNat 64 places)) (whole : Slot m.data (sp+32) (.ofNat 64 width))
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (Spec.fixedField v places width).toList ∧
      (Spec.fixedField v places width).length ≤ 93 ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4512) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,path,fr,src⟩ := convert val
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+4157)
  obtain ⟨l,rfl⟩ := splitGas j 2451
  obtain ⟨i,c,d,le,fc,hd,data,fit,kd,ed⟩ := scaleValue hb src short (stack.keep kb)
    (frac.keep (by decide) kb (by decide)) l
  obtain ⟨r,rfl⟩ := splitGas i 1706
  have keep := kb.trans kd
  obtain ⟨g,t,u,low,ft,size,bound,last,ku,eu⟩ := renderField hd data fit short limit
    (stack.keep keep) (whole.keep (by decide) keep (by decide)) r
  exact ⟨g,t,u,by omega,(Scratch.frame fr).trans (fc.trans ft),size,bound,last,
    keep.trans ku,by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print.Using
