import GWBasic.Proofs.Text.Print.Using.Prefix
import GWBasic.Proofs.Text.Expression.Calls.Load

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge splitGas Scratch)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Builtin.Str (fixed)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {b : UInt8}
  {rs : List XReg} {cs : List Char} {c : Char} {v : Spec.Value} {neg : Bool} {d e : MachineData}
  {p : Word} {z : Nat} {a : CPU.State}

/-! Pad to the left when the number fits. A field that is too narrow receives a single percent sign in place of padding. -/

structure Sized (s : CPU.State) (cs : List Char) : Prop extends TextAt s cs where
  len : s.get .X6 = .ofNat 64 cs.length

theorem Sized.keep (h : Sized s cs) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X19,.X6], r ∉ rs := by decide) : Sized t cs :=
  ⟨⟨h.toSuffix.same fr.mem,(fr.reg _ (keep _ (by decide))).trans h.ptr⟩,
    (fr.reg _ (keep _ (by decide))).trans h.len⟩

private theorem lengthAdd (h : TextAt s (c::cs)) (len : s.get .X6 = .ofNat 64 cs.length) :
    Sized (s.put .X6 (s.get .X6+1)) (c::cs) := by
  refine ⟨⟨h.toSuffix.same rfl,by simp [get_put,h.ptr]⟩,?_⟩
  simp [get_put,len,BitVec.ofNat_add]

theorem over (h : At n textpc%L.fieldLength_20 s m) (buf : Sized s cs)
    (room : cs.length < 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t ('%'::cs) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have path : Path 2 textpc%L.fieldLength_20 s textpc%L.fieldLength_28 (prior s '%') := by
    have p := steps% L.fieldLength_20 .. L.fieldLength_24 from s
    simp only [get_put,reduceCtorEq,ite_false] at p
    exact p
  obtain ⟨j,a,b,lo,fa,eq,last,hb,kb,eb⟩ := prepend h buf.toTextAt room (by decide) path (gas+2)
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.fieldLength_32 a) (g+1)
  obtain ⟨u,hu,ku,eu⟩ := hd.step (textstep%L.fieldLength_36 _) g
  have ft : Frame a (a.put .X6 (a.get .X6+1)) [.X6] := Frame.refl.put (by decide)
  exact ⟨g,_,u,by omega,fa.trans (Scratch.frame ft),lengthAdd last ((eq _ (by decide)).trans buf.len),
    hu,kb.trans (kd.trans ku),by rw [eb,ed,eu]⟩

theorem blank (h : At n textpc%L.fieldPad s m) (buf : Sized s cs)
    (target : s.get .X5 = .ofNat 64 width) (small : cs.length < width) (short : width ≤ 24) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (' '::cs) ∧ t.get .X5 = .ofNat 64 width ∧
      At n (if cs.length+1 < width then textpc%L.fieldPad else textpc%L.fieldOutput) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have path : Path 2 textpc%L.fieldPad s textpc%L.fieldPad_8 (prior s ' ') := by
    have p := steps% L.fieldPad .. L.fieldPad_4 from s
    simp only [get_put,reduceCtorEq,ite_false] at p
    exact p
  obtain ⟨j,a,b,lo,fa,eq,last,hb,kb,eb⟩ := prepend h buf.toTextAt (by omega) (by decide) path (gas+3)
  obtain ⟨g,rfl⟩ := splitGas j 3
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.fieldPad_12 a) (g+2)
  let r := a.put .X6 (a.get .X6+1)
  have size := lengthAdd last ((eq _ (by decide)).trans buf.len)
  have f : Frame a r [.X6] := Frame.refl.put (by decide)
  have pos := (f.reg .X5 (by decide)).trans ((eq _ (by decide)).trans target)
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.fieldPad_16 r) (g+1)
  rw [BitVec.shiftLeft_zero] at he
  let t := compared r .X6 (r.get .X5)
  have test : (!t.ge) = true ↔ cs.length+1 < width := by
    rw [compared_ge,show r.get .X6 = .ofNat 64 (cs.length+1) from size.len,pos,
      Bool.not_eq_true',decide_eq_false_iff_not,Entry.Store.ofNat_ge (by omega) (by omega)];omega
  obtain ⟨u,hu,ku,eu⟩ := he.step (textstep%L.fieldPad_20 t) g
  simp only [test] at hu
  have fc : Frame r t [] := Frame.refl.cmp
  exact ⟨g,t,u,by omega,fa.trans (Scratch.frame f.cmp),size.keep fc,(fc.reg _ (by decide)).trans pos,
    hu,kb.trans (kd.trans (ke.trans ku)),by rw [eb,ed,ee,eu]⟩

/-! Prove the padding loop by the number of cells remaining. It stops exactly at the field width. -/

theorem spaces (h : At n (if cs.length < width then textpc%L.fieldPad else textpc%L.fieldOutput) s m)
    (buf : Sized s cs) (target : s.get .X5 = .ofNat 64 width) (small : cs.length ≤ width)
    (short : width ≤ 24) (k : Nat) (count : width = cs.length+k) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (List.replicate k ' ' ++ cs) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6*k) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction k generalizing s m cs gas with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    exact ⟨gas,s,m,Nat.le_refl _,Scratch.refl,buf,h,.refl _,rfl⟩
  | succ k ih =>
    rw [ite_eq_left (by omega)] at h
    obtain ⟨j,a,b,le,fa,buf',pos,hb,kb,eb⟩ := blank h buf target (by omega) short (gas+6*k)
    obtain ⟨l,rfl⟩ := splitGas j (6*k)
    obtain ⟨g,t,u,low,ft,result,last,ku,eu⟩ := ih (cs:=' '::cs) hb buf' pos
      (by rw [List.length_cons];omega) (by rw [List.length_cons];omega) l
    rw [List.replicate_succ',List.append_assoc]
    exact ⟨g,t,u,by omega,fa.trans ft,result,last,kb.trans ku,by rw [Nat.mul_succ,←Nat.add_assoc,eb,eu]⟩

def aligned (cs : List Char) (width : Nat) :=
  if cs.length > width then '%'::cs else List.replicate (width-cs.length) ' ' ++ cs

theorem align (h : At n textpc%L.fieldLength_8 s m) (buf : Sized s cs)
    (target : s.get .X5 = .ofNat 64 width) (room : cs.length < 128) (short : width ≤ 24) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (aligned cs width) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+147) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := compared s .X6 (s.get .X5)
  have f : Frame s a [] := Frame.refl.cmp
  have eq : a.equal = true ↔ cs.length = width := by
    rw [compared_eq,buf.len,target,beq_iff_eq];exact Entry.Store.ofNat_eq (by omega) (by omega)
  have test : (!a.ge) = true ↔ cs.length < width := by
    rw [compared_ge,buf.len,target,Bool.not_eq_true',decide_eq_false_iff_not,
      Entry.Store.ofNat_ge (by omega) (by omega)];omega
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldLength_8 s) (gas+146)
  rw [BitVec.shiftLeft_zero] at hb
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.fieldLength_12 a) (gas+145)
  by_cases same : cs.length = width
  · rw [ite_eq_left (eq.mpr same)] at hd
    rw [aligned,ite_eq_right (by omega),show width-cs.length = 0 by omega]
    exact ⟨_,a,d,by omega,Scratch.frame f,buf.keep f,hd,kb.trans kd,eb.trans ed⟩
  rw [ite_eq_right (mt eq.mp same)] at hd
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.fieldLength_16 a) (gas+144)
  by_cases long : cs.length > width
  · rw [ite_eq_right (mt test.mp (by omega))] at he
    rw [aligned,ite_eq_left long]
    obtain ⟨g,t,u,le,fr,last,hu,ku,eu⟩ := over he (buf.keep f) room (gas+139)
    exact ⟨g,t,u,by omega,(Scratch.frame f).trans fr,last,hu,kb.trans (kd.trans (ke.trans ku)),
      by rw [eb,ed,ee,eu]⟩
  have lt : cs.length < width := by omega
  rw [ite_eq_left (test.mpr lt)] at he
  rw [aligned,ite_eq_right long]
  obtain ⟨j,cost⟩ := splitGas (gas+144) (6*(width-cs.length))
  obtain ⟨g,t,u,le,fr,last,hu,ku,eu⟩ := spaces (by rw [ite_eq_left lt];exact he) (buf.keep f)
    ((f.reg _ (by decide)).trans target) (by omega) short (width-cs.length) (by omega) j
  exact ⟨g,t,u,by omega,(Scratch.frame f).trans fr,last,hu,kb.trans (kd.trans (ke.trans ku)),
    by rw [eb,ed,ee,cost,eu]⟩

/-! Read the saved field width from the USING frame. The resulting low-memory buffer is exactly the fixed field produced by the specification. -/

open Expression.Calls (Space Slot)

abbrev sp := 262080

theorem finish (h : At n textpc%L.fieldLength s m) (buf : TextAt s cs)
    (base : s.get .X8 = 64640) (room : cs.length < 128) (short : width ≤ 24)
    (stack : Space m.data sp) (slot : Slot m.data (sp+32) (.ofNat 64 width)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (aligned cs width) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+149) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldLength _) (gas+148)
  rw [BitVec.shiftLeft_zero] at hb
  obtain ⟨d,hd,kd,ed⟩ := Expression.Calls.one hb (stack.keep kb) .X5 32
    (slot.keep (by decide) kb (by decide)) (gas+147)
  let a := (s.put .X6 (s.get .X8-s.get .X19)).put .X5 (.ofNat 64 width)
  have f : Frame s a [.X6,.X5] := (Frame.refl.put (by decide)).put (by decide)
  have size : Sized a cs := by
    refine ⟨⟨buf.toSuffix.same f.mem,(f.reg _ (by decide)).trans buf.ptr⟩,?_⟩
    rw [show a.get .X6 = s.get .X8 - s.get .X19 by simp [a,get_put],base,buf.ptr]
    change BitVec.ofNat 64 64640 - _ = _
    have eq : 64640 = cs.length + offset cs := by unfold offset;omega
    conv => lhs;lhs;rw [eq,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨g,t,u,le,ft,out,last,ku,eu⟩ := align hd size (width:=width) (by simp [get_put]) room short gas
  exact ⟨g,t,u,le,(Scratch.frame f).trans ft,out,last,kb.trans (kd.trans ku),by rw [eb,ed,eu]⟩

def withSign (neg : Bool) (z places : Nat) :=
  if neg && z != 0 then '-'::body z places else body z places

theorem spelling (v : Spec.Value) (places width : Nat) :
    (Spec.fixedField v places width).toList = aligned (withSign v.negative (amount v places) places) width := by
  have eq : (signed v.negative (amount v places) places).toList = withSign v.negative (amount v places) places := by
    unfold signed withSign body
    split <;> simp
  rw [field,pad,aligned,←eq,String.length_toList]
  split <;> simp

theorem renderField (h : At n textpc%L.renderField s m) (data : Render s (amount v places) places v.negative)
    (small : amount v places < 10^90) (short : places ≤ 24) (limit : width ≤ 24)
    (stack : Space m.data sp) (slot : Slot m.data (sp+32) (.ofNat 64 width)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (Spec.fixedField v places width).toList ∧
      (Spec.fixedField v places width).length ≤ 93 ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1706) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have len := bound small short
  obtain ⟨j,a,b,i,lo,fa,hb,state,kb,eb⟩ := renderBody h data small short (gas+153)
  obtain ⟨l,rfl⟩ := splitGas j 4
  obtain ⟨p,c,d,le,fc,buf,base,hd,kd,ed⟩ := minus hb state (by omega) l
  obtain ⟨r,rfl⟩ := splitGas p 149
  have fit : (withSign v.negative (amount v places) places).length ≤ 92 := by
    unfold withSign;split
    · rw [List.length_cons];omega
    · omega
  have same := kb.trans kd
  obtain ⟨g,t,u,low,ft,size,last,ku,eu⟩ := finish (cs:=withSign v.negative (amount v places) places)
    hd buf base (by omega) limit (stack.keep same) (slot.keep (by decide) same (by decide)) r
  refine ⟨g,t,u,by omega,fa.trans (fc.trans ft),by rw [spelling];exact size,?_,last,same.trans ku,by rw [eb,ed,eu]⟩
  rw [←String.length_toList,spelling,aligned]
  split <;> simp only [List.length_cons,List.length_append,List.length_replicate] <;> omega

end GWBasic.Proofs.Text.Print.Using
