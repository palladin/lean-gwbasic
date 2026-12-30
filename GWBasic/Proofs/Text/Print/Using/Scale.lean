import GWBasic.Proofs.Text.Print.Using.Move

/-! In mode 2 the shared MBF formatter returns the rounded significand and biased exponent before ordinary digit generation. -/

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


structure Rounded (s : CPU.State) (prec : Precision) (z : Nat) (power : Int) : Prop where
  code : s.get .X15 = widthCode prec
  exponent : s.get .X16 = bias power
  value : (s.get .X17).toNat = z
  lo : -56 ≤ power
  hi : power ≤ 50
  digits : 10^(prec.digits - 1) ≤ z ∧ z ≤ 10^prec.digits

open Entry.Scan.Extended (segment internal segment_exec) in
theorem scale (regs : Entry.Packed.Number prec x s) (h : Entry.Packed.Normal prec x.m)
    (pos : 0 < x.e) (bound : x.e ≤ 255) (mode : s.get .X7 = 2) :
    ∃ t, Path 2031 textpc%L.format_16 s textpc%L.usingRounded t ∧ Frame s t scaleRegs ∧
      Rounded t prec (decimalDigits prec x).1 (decimalDigits prec x).2 := by
  obtain ⟨i,a,fi,init,fa,num,val,ok,lo,hi,stop⟩ := scaling regs h pos bound 111
  let y := (scaled prec x).1
  have final : Entry.Scan.Extended.Format.Ready prec (y.rounded prec false) := ready ok stop
  obtain ⟨i',rfl⟩ := splitGas i 29
  obtain ⟨j,b,fj,rounded,fb,num'⟩ := roundCall num ok.1 textpc%L.lowerDone_4 i'
  have cut : segment (i'+29) textpc%L.lowerDone a = segment j textpc%L.lowerDone_4 b := by
    rw [internal (textstep%L.lowerDone _)];exact rounded
  let q := shifts prec (y.rounded prec false)
  have shifts : q ≤ 13 := final.count.2
  obtain ⟨k,rfl⟩ : ∃ k, j = k+5*q+10+1 := ⟨j-(5*q+11),by omega⟩
  have link : Frame b (b.put .X30 textpc%L.lowerDone_8) [.X30] := Frame.refl.put (by decide)
  have limits := limits prec
  have range := final.range
  obtain ⟨l,c,fl,near,fc,value⟩ := nearest (x:=y.rounded prec false) (num'.frame link)
    (by omega) (by omega) k
  rw [show CPU.returnPC (b.put .X30 textpc%L.lowerDone_8) .X30 = textpc%L.lowerDone_8 by
    rw [CPU.returnPC,get_put,ite_eq_left rfl];rfl] at near
  have fr : Frame a c scaleRegs := (fb.weaken (by decide)).trans
    ((link.weaken (by decide)).trans (fc.weaken (by decide)))
  have live := fa.trans fr
  have check : c.get .X7 = 2 := (live.reg _ (by decide)).trans mode
  obtain ⟨g,rfl⟩ := splitGas l 2
  let t := compared c .X7 2
  have run : segment 2031 textpc%L.format_16 s = segment g textpc%L.usingRounded t := by
    change segment (111+1920) textpc%L.format_16 s = _
    rw [init,cut,internal (textstep%L.lowerDone_4 _),near,internal (textstep%L.lowerDone_8 _),
      internal (textstep%L.lowerDone_12 _),ite_eq_left (by rw [compared_eq,check];rfl)]
  have keep : Frame s t scaleRegs := live.cmp
  refine ⟨t,Path.segment (segment_exec run) (by omega),keep,(keep.reg _ (by decide)).trans regs.code,
    ?_,?_,lo,hi,final.digits⟩
  · have same := (fc.reg .X16 (by decide)).trans ((link.reg _ (by decide)).trans (fb.reg _ (by decide)))
    exact same.trans val
  · exact value

end GWBasic.Proofs.Text.Print.Using
