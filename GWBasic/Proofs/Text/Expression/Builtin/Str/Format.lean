import GWBasic.Proofs.Text.Expression.Builtin.Str.Prepare

/-! Use the checked decimal formatter in display mode. Only its low-memory scratch region can change. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}


open Interactive.Entry.Scan.Extended (segment_exec)
open Interactive.Entry.Scan.Extended.Format (Output)

abbrev fixed : List XReg := [.X1,.X4,.X9,.X10,.X11,.X12,.X13,.X24]

theorem digits (h : At n textpc%L.format s m)
    (value : Prepared s v) (mode : s.get .X7 = 0)
    (link : CPU.returnPC s .X30 = textpc%L.stringDigits_8) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Scratch 65408 s t fixed ∧ At n textpc%L.stringDigits_8 t u ∧
      Output false v.magnitudeText t ∧ t.get .X6 = .ofNat 64 (encoded v.magnitudeText).length ∧
      t.get .X23 = signWord v.negative ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2664) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨x,held,flt,neg,txt⟩ := value
  have rep : ∃ p bits, Entry.Packed.Number p (unpack p bits) s ∧ bits < 2^(p.width+8) ∧
      Spec.MBF.render p bits false = v.magnitudeText := by
    cases x with
    | integer => exact False.elim (flt rfl)
    | single f => exact ⟨.single,_,held.2,f.bits.toNat_lt,txt⟩
    | double f => exact ⟨.double,_,held.2,f.bits.toNat_lt,txt⟩
  obtain ⟨p,bits,num,fit,read⟩ := rep
  obtain ⟨g,t,le,run,fr,out,len⟩ := Entry.Scan.Extended.Format.format (listing:=false) num fit mode gas
  rw [link] at run
  rw [read] at out len
  obtain ⟨u,last,k,eq⟩ := scanned h (segment_exec run)
  exact ⟨g,t,u,le,fr.weaken (by decide) (by decide),last,out,len,
    by rw [fr.reg _ (by decide),held.1,neg],k,eq⟩

theorem format (h : At n textpc%L.numberString s m) (val : Holds s v) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Scratch 65408 s t fixed ∧ At n textpc%L.stringDigits_8 t u ∧
      Output false v.magnitudeText t ∧ t.get .X6 = .ofNat 64 (encoded v.magnitudeText).length ∧
      t.get .X23 = signWord v.negative ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3023) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,r,a,le,fr,hr,⟨x,held,flt,neg,txt⟩,ka,ea⟩ := prepare h val (gas+2666)
  obtain ⟨j,rfl⟩ := splitGas i 2
  have path := steps% L.stringDigits .. L.stringDigits_4 from r
  let z := (r.put .X7 0).put .X30 (textpc%L.stringDigits_8).toUInt64.toBitVec
  have fz : Frame r z [.X7,.X30] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨l,b,more,hz,kb,eb⟩ := hr.walk path j
  obtain ⟨k,rfl⟩ := splitGas l 2664
  have ready : Prepared z v := ⟨x,held.frame fz,flt,neg,txt⟩
  obtain ⟨g,t,u,fuel,ft,last,out,len,sign,ku,eu⟩ := digits hz ready
    (by simp [get_put]) (by unfold CPU.returnPC;rw [get_put,ite_eq_left rfl];rfl) k
  exact ⟨g,t,u,by omega,(Scratch.frame fr).trans ((Scratch.frame fz).trans ft),
    last,out,len,sign,ka.trans (kb.trans ku),ea.trans (eb.trans eu)⟩

end GWBasic.Proofs.Text.Expression.Builtin.Str
