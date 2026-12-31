import GWBasic.Proofs.Text.Print.Using.Scale

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq splitGas Scratch widthCode)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Calls (Space Slot)
open Spec.Text (Field)
open Spec.MBF (Precision Magnitude decimalDigits)
open Entry.Scan.Extended.Format

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width : Nat} {b : UInt8}
  {c : Char} {v : Spec.Value} {neg : Bool} {d e : MachineData} {p : Word} {z : Nat} {a : CPU.State}
  {fmt : Field} {prec : Precision} {x : Magnitude} {power : Int}

/-! Single precision uses seven significant digits and double precision uses sixteen. Remove the bias and add the saved count of decimal places. -/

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

/-! Promote an integer through the real conversion routine before formatting. The register value represents the exact integer, including the magnitude of -32768. -/

section
open Entry.Packed (Number Holds Storable)
open Entry.Scan.Extended.Conversion (intBound fromLow fromSmall)

verify_text L.usingItem .. L.usingItem_24

structure Source (s : CPU.State) (v : Spec.Value) : Prop where
  sign : s.get .X23 = Entry.Packed.signWord v.negative
  number : ∃ prec x, Number prec x s ∧ Storable prec x ∧ ∀ places,
    amount v places = decimal prec x places

abbrev convertRegs : List XReg := .X30 :: .X8 :: Entry.Conversion.regs

open Entry.Scan.Extended.Conversion in
private theorem promote {i : Int16} (val : Holds s (.integer i))
    (code : s.get .X8 = 4) (link : CPU.returnPC s .X30 = textpc%L.usingFloat) :
    ∃ t, Path 351 textpc%L.convert s textpc%L.usingFloat t ∧ Frame s t Entry.Conversion.regs ∧
      Source t (.integer i) := by
  obtain ⟨j,r,le,first,fr⟩ := Entry.Scan.Extended.Conversion.select (v:=.integer i)
    (kind:=.single) val.width_eq code 345
  obtain ⟨l,rfl⟩ := splitGas j 345
  let a := (r.put .X15 (r.get .X8)).put .X21 0
  have fa : Frame r a [.X15,.X21] := (Frame.refl.put (by decide)).put (by decide)
  have input := val.frame fr
  obtain ⟨g,t,fuel,run,ft,num⟩ := fromLow (s:=a) (p:=.single) (n:=i.toInt.natAbs)
    (by simp [a,get_put,fr.reg .X8 (by decide),code,widthCode]) (by simp [a,get_put])
    (by rw [fa.reg _ (by decide),input.2.2]) l
  have ret : CPU.returnPC a .X30 = textpc%L.usingFloat := by
    rw [CPU.returnPC,fa.reg _ (by decide),fr.reg _ (by decide)];exact link
  rw [ret] at run
  have path : Entry.Scan.Extended.exec 351 textpc%L.convert s =
      Entry.Scan.Extended.exec g textpc%L.usingFloat t := by
    apply first.trans
    change Entry.Scan.Extended.exec (l+345) textpc%L.promoteInteger r = _
    rw [Entry.Scan.Extended.more (textstep%L.promoteInteger _),
      Entry.Scan.Extended.more (textstep%L.promoteInteger_4 _),
      Entry.Scan.Extended.more (textstep%L.promoteInteger_8 _)]
    exact run
  have all : Frame s t Entry.Conversion.regs := (fr.weaken (by decide)).trans
    ((fa.weaken (by decide)).trans (ft.weaken (by decide)))
  exact ⟨t,Path.segment path (by omega),all,(ft.reg _ (by decide)).trans
    ((fa.reg _ (by decide)).trans input.1),.single,_,num,(fromSmall _ (intBound i)).1,integer i⟩

theorem convert (val : Holds s v) :
    ∃ t, Path 355 textpc%L.usingItem_12 s textpc%L.usingFloat t ∧ Frame s t convertRegs ∧ Source t v := by
  let a := compared s .X15 2
  have fr : Frame s a [] := Frame.refl.cmp
  have test := steps% L.usingItem_12 .. L.usingItem_16 from s
  cases v with
  | integer i =>
    rw [ite_eq_right (by rw [compared_eq,val.2.1];decide)] at test
    let r := (a.put .X8 4).put .X30 textpc%L.usingFloat
    have link : Frame s r [.X8,.X30] := ((fr.weaken (by decide)).put (by decide)).put (by decide)
    obtain ⟨t,path,ft,result⟩ := promote (val.frame link) (by simp [r,get_put])
      (by simp [CPU.returnPC,r,get_put];rfl)
    exact ⟨t,(test.add (steps% L.usingItem_20 .. L.usingItem_24 from a)).add path,
      (link.weaken (by decide)).trans (ft.weaken (by decide)),result⟩
  | single f | double f =>
    rw [ite_eq_left (by rw [compared_eq,val.width_eq,Spec.Value.kind];decide)] at test
    exact ⟨a,test.extend (by decide),fr.weaken (by decide),(fr.reg _ (by decide)).trans val.1,
      _,_,(val.frame fr).2,Entry.Packed.storable_unpack _ _ f.bits.toNat_lt,fun _ => rfl⟩

end

/-! Nonzero values take the rounding branch of the formatter. Zero goes straight to the field loop with an empty scale. -/

section
open Entry.Packed (Number Normal)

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

end

/-! Starting at the type check for a numeric item, build the exact string from fixedField and preserve all caller data below the scratch region. -/

open Entry.Packed (Holds)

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
