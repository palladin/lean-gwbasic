import GWBasic.Proofs.Text.Expression.Builtin.Str.Integer
import GWBasic.Proofs.Text.Expression.Builtin.Unary
import GWBasic.Proofs.Interactive.Conversion.Convert
import GWBasic.Proofs.Text.Expression.Scanned
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Interactive.Format.Render

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)

variable {n k j : Nat} {x : Magnitude} {z : Int16} {s t : CPU.State} {gas : Nat}
  {m u : MachineState} {v : Value} {b : UInt8}

/-! Integer arguments to STR$ are promoted exactly before entering the common decimal formatter. -/

section
open Interactive.Entry.Scan.Extended.Conversion (intBound intZero fromSmall)
open Interactive.Entry.Scan.Extended renaming exec → scanRun
open Interactive.Entry.Conversion (single_pack)

verify_text L.numberString .. L.stringDigits_20
verify_text L.stringDigits_28 .. L.stringDigits_36
verify_text L.positiveText_4 .. L.positiveText_8
verify_text L.copyDigitsText_8 .. L.copyDigitsText_24

abbrev changes : List XReg := .X30 :: .X8 :: Entry.Conversion.regs

def float (z : Int16) := Spec.MBF.pack .single (Value.integer z).negative (fromNat .single z.toInt.natAbs)

theorem sign (z : Int16) : (float z).negative = (Value.integer z).negative := by
  obtain ⟨ok,align,zero⟩ := fromSmall .single (intBound z)
  rcases ok with eq | ⟨norm,pos,hi⟩
  · have off := intZero z (zero (by rw [eq]))
    unfold float
    rw [eq,off];rfl
  · exact (single_pack norm pos hi align _).1

def Prepared (s : CPU.State) (v : Value) :=
  ∃ x : Value, Holds s x ∧ x.kind ≠ .integer ∧ x.negative = v.negative ∧ x.magnitudeText = v.magnitudeText

theorem convert (h : At n textpc%L.convert s m) (val : Holds s (.integer z))
    (code : s.get .X8 = 4) (link : CPU.returnPC s .X30 = textpc%L.stringDigits) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.stringDigits t u ∧
      Prepared t (.integer z) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+351) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,r,le,first,fr⟩ := Entry.Scan.Extended.Conversion.select (v:=.integer z)
    (kind:=.single) val.width_eq code (gas+345)
  obtain ⟨j,rfl⟩ := splitGas a 345
  have num := val.frame fr
  obtain ⟨g,t,le',run,ft,held⟩ := Entry.Scan.Extended.Conversion.promote (p:=.single)
    ((fr.reg _ (by decide)).trans code) num.2.2 num.1 (intBound z) (intZero z) j
  have ret : CPU.returnPC r .X30 = textpc%L.stringDigits := by
    rw [CPU.returnPC, fr.reg _ (by decide)];exact link
  rw [ret] at run
  have path : scanRun (gas+351) textpc%L.convert s = scanRun g textpc%L.stringDigits t :=
    first.trans run
  obtain ⟨u,after,kept,eq⟩ := scanned h path
  exact ⟨g,t,u,by omega,(fr.weaken (by decide)).trans (ft.weaken (by decide)),after,
    ⟨float z,held,(by change Spec.NumericType.single ≠ .integer;decide),sign z,promote (intBound z)⟩,kept,eq⟩

end

/-! Dispatch by argument width, calling convert only for signed integer operands. -/

theorem prepare (h : At n textpc%L.numberString s m) (val : Holds s v) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.stringDigits t u ∧
      Prepared t v ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+357) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have path := steps% L.numberString .. L.numberString_4 from s
  have ok : s.get .X15 ≠ 1#64 := by rw [val.width_eq];cases v <;> simp only [Value.kind] <;> decide
  rw [ite_eq_right (by rw [compared_eq,beq_iff_eq];exact ok)] at path
  have part := extendStep (extendStep (extendStep path (textstep%L.numberString_8 _))
    (textstep%L.numberString_12 _)) (textstep%L.numberString_16 _)
  let a := compared ((compared s .X15 1).put .X8 4) .X15 2
  have fa : Frame s a [.X8] := (Frame.refl.cmp.put (by decide)).cmp
  by_cases int : v.kind = .integer
  · have eq : s.get .X15 = 2 := by rw [val.width_eq,int];rfl
    rw [ite_eq_right (by simp [compared_eq,get_put,get_compared,eq])] at part
    have enter := extendStep part (textstep%L.numberString_20 _)
    let q := a.put .X30 (textpc%L.stringDigits).toUInt64.toBitVec
    have fq : Frame s q [.X30,.X8] := (fa.weaken (by decide)).put (by decide)
    obtain ⟨l,u,bound,start,old,run⟩ := h.walk enter (gas+351)
    obtain ⟨j,rfl⟩ := splitGas l 351
    cases v with
    | single | double => cases int
    | integer z =>
      obtain ⟨g,t,w,le,fr,last,result,k,x⟩ := convert start (val.frame fq)
        (by simp [get_put,get_compared]) (by unfold CPU.returnPC;simp [get_put];rfl) j
      exact ⟨g,t,w,by omega,(fq.weaken (by decide)).trans fr,last,result,old.trans k,run.trans x⟩
  · have eq : s.get .X15 ≠ 2#64 := by rw [val.width_eq];cases v <;> first | cases (int rfl) | (simp only [Value.kind];decide)
    rw [ite_eq_left (by simp [compared_eq,get_put,get_compared,eq])] at part
    obtain ⟨g,u,le,last,k,x⟩ := h.walk part (gas+352)
    exact ⟨g,a,u,by omega,fa.weaken (by decide),last,⟨v,val.frame fa,int,rfl,rfl⟩,k,x⟩

/-! Use the checked decimal formatter in display mode. Only its low-memory scratch region can change. -/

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
