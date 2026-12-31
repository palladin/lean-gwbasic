import GWBasic.Proofs.Text.Expression.Builtin.Val.Memory
import GWBasic.Proofs.Text.Expression.Builtin.FirstByte

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars)

variable {s t r : CPU.State} {pc dst : Int64} {gas n j k p : Nat} {m u : MachineState}
  {rs : List XReg} {d : MachineData} {i : Word} {v : Value} {x : String} {bs out : List UInt8}
  {b : UInt8}

/-! The skip branches in copyValue discard exactly spaces, tabs and line feeds. -/

verify_text L.parseValue_16 .. L.copyValue_8
verify_text L.copyValue_16 .. L.copyValue_32
verify_text L.copyValue_40 .. L.copyValue_44

abbrev changes : List XReg := [.X0,.X3,.X19]

def copyPC (b : UInt8) : Int64 := if takeByte b then textpc%L.copyValue_36 else textpc%L.copyValue

theorem classify (val : s.get .X0 = CPU.widen b) :
    ∃ t, Frame s t [.X19] ∧ Path 5 textpc%L.copyValue_16 s (copyPC b) t := by
  have path := steps% L.copyValue_16 .. L.copyValue_20 from s
  have space : CPU.widen b = 32 ↔ b = 32 := (by decide +kernel : ∀ b : UInt8, CPU.widen b = 32 ↔ b = 32) b
  by_cases blank : b = 32
  · rw [ite_eq_left (by rw [compared_eq,beq_iff_eq,val];exact space.mpr blank)] at path
    rw [copyPC,ite_eq_right (by rw [takeByte_iff];simp [blank])]
    exact ⟨_,Frame.refl.cmp,path.extend (by decide)⟩
  rw [ite_eq_right (by simp only [compared_eq,beq_iff_eq,val,space,blank,not_false_eq_true])] at path
  have rest := extendStep (extendStep (extendStep path (textstep%L.copyValue_24 _))
    (textstep%L.copyValue_28 _)) (textstep%L.copyValue_32 _)
  have valid : 2 ≤ CPU.widen b - 9 ↔ b ≠ 9 ∧ b ≠ 10 :=
    (by decide +kernel : ∀ b : UInt8, 2 ≤ CPU.widen b - 9 ↔ b ≠ 9 ∧ b ≠ 10) b
  have eq : takeByte b = true ↔ b ≠ 9 ∧ b ≠ 10 := by simp [takeByte_iff,blank]
  simp only [compared_ge,get_put,ite_true,get_compared,val,Bool.not_eq_true',decide_eq_false_iff_not,
    valid,ite_not] at rest
  unfold copyPC
  simp only [eq]
  exact ⟨_,(Frame.refl.cmp.put (by decide)).cmp,rest⟩

theorem read (h : At n textpc%L.copyValue s m) (span : Span s m.data i x j out)
    (lt : j < (Variables.chars x).length) (gas : Nat) :
    let b := (Variables.chars x)[j]
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (copyPC b) t u ∧
      t.get .X3 = .ofNat 64 (j+1) ∧ t.get .X0 = CPU.widen b ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let b := (Variables.chars x)[j]
  have short := span.slot.short
  have ne : s.get .X3 ≠ s.get .X8 := by
    have size : j < x.length := by simpa [Variables.chars,String.length_toList] using lt
    rw [span.idx,span.len,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  let q := compared s .X3 (s.get .X8 <<< 0)
  let a := q.put .X3 (q.get .X3 + 1)
  have fa : Frame s a changes := Frame.refl.cmp.put (by decide)
  have inc : a.get .X3 = .ofNat 64 (j+1) := by
    simp [a,q,get_put,get_compared,span.idx];simp only [BitVec.ofNat_add]
  have loc : a.get .X17 + a.get .X3 = address i + .ofNat 64 (j+1) := by
    rw [fa.reg _ (by decide),span.src,inc]
  obtain ⟨m₁,h₁,k₁,e₁⟩ := h.step (textstep%L.copyValue s) (gas+8)
  obtain ⟨m₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.copyValue_4 q) (gas+7)
  rw [ite_eq_right (by simp [q,compared_eq,ne])] at h₂
  obtain ⟨m₃,h₃,k₃,e₃⟩ := h₂.step (textstep%L.copyValue_8 q) (gas+6)
  have act := Temps.loadIndexed (pc:=textpc%L.copyValue_12) (h₃.rep.state.data.pc a.pc)
    .X0 .X17 .X3 loc ((span.slot.keep (k₁.trans (k₂.trans k₃))).chars j lt)
  obtain ⟨m₄,h₄,k₄,e₄⟩ := h₃.assign act (gas+5)
  let r := a.put .X0 (CPU.widen b)
  have value : r.get .X0 = CPU.widen b := by rw [get_put,ite_eq_left rfl]
  obtain ⟨t,ft,path⟩ := classify value
  obtain ⟨g,u,le,last,k,eq⟩ := h₄.walk path gas
  refine ⟨g,t,u,le,(fa.put (by decide)).trans (ft.weaken (by decide)),last,?_,
    (ft.reg _ (by decide)).trans value,k₁.trans (k₂.trans (k₃.trans (k₄.trans k))),
    e₁.trans (e₂.trans (e₃.trans (e₄.trans eq)))⟩
  rw [ft.reg _ (by decide)];simp [r,get_put,inc]

/-! A retained character extends page zero by exactly one byte. Skipped blanks leave the output cursor alone. -/

theorem append (h : At n (copyPC b) s m) (span : Span t u.data i x j out)
    (lt : j < x.length) (fr : Frame t s changes) (high : CPU.PreservesUpper u.data m.data)
    (idx : s.get .X3 = .ofNat 64 (j+1)) (byte : s.get .X0 = CPU.widen b) (gas : Nat) :
    ∃ g r v, gas ≤ g ∧ Memory s r ∧ At n textpc%L.copyValue r v ∧
      Span r v.data i x (j+1) (out ++ [b].filter takeByte) ∧ CPU.PreservesUpper m.data v.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none v) := by
  have ptr := (fr.reg .X17 (by decide)).trans span.src
  have len := (fr.reg .X8 (by decide)).trans span.len
  have dst := (fr.reg .X2 (by decide)).trans span.dest
  have data := span.bytes.same fr.mem
  have bound := span.size
  have short := span.slot.short
  by_cases useByte : takeByte b
  · rw [copyPC,ite_eq_left useByte] at h
    simp only [List.filter_cons,useByte,ite_true,List.filter_nil]
    have low : CPU.byte (s.get .X0) = b := by rw [byte,Entry.byte_widen]
    obtain ⟨a,ha,ka,ea⟩ := Binary.lowStore h dst (by omega) low (gas+2)
    let w := s.write (.ofNat 64 out.length) b
    let r := w.put .X2 (w.get .X2 + 1)
    obtain ⟨d,hd,kd,ed⟩ := ha.step (textstep%L.copyValue_40 w) (gas+1)
    obtain ⟨v,last,k,eq⟩ := hd.step (textstep%L.copyValue_44 r) gas
    have mem : Memory s w := Memory.byte _ (by omega) _
    have endFrame : Frame w r [.X2] := Frame.refl.put (by decide)
    have shifted : bytesAt w 0 (out ++ [b]) := by
      simpa only [Nat.zero_add] using data.push (by omega) b
    have upper := ka.trans (kd.trans k)
    refine ⟨gas,r,v,Nat.le_refl _,mem.trans (.frame endFrame),last,
      ⟨span.slot.keep (high.trans upper),lt,by simp;omega,?_,?_,?_,?_,shifted.same rfl⟩,
      upper,ea.trans (ed.trans eq)⟩
    all_goals simp [r,w,get_put,get_write,ptr,len,idx,dst]
    simp only [BitVec.ofNat_add]
  · rw [copyPC,ite_eq_right useByte] at h
    simp only [List.filter_cons,useByte,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
    exact ⟨gas+3,s,m,by omega,.frame (Frame.refl (rs:=[])),h,
      ⟨span.slot.keep high,lt,by omega,ptr,len,idx,dst,data⟩,.refl _,rfl⟩

/-! Induct over the remaining string length, including embedded zero and non-ASCII bytes. -/

theorem loop {s : CPU.State} {j : Nat} {m : MachineState} {out : List UInt8}
    (h : At n textpc%L.copyValue s m) (span : Span s m.data i x j out) (gas : Nat) :
    let data := out ++ ((Variables.chars x).drop j).filter takeByte
    ∃ g t u, gas ≤ g ∧ Memory s t ∧ At n textpc%L.valueStart t u ∧
      Span t u.data i x x.length data ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+12*(x.length-j)+2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have pos := span.pos
  have size : (Variables.chars x).length = x.length := by simp [Variables.chars,String.length_toList]
  by_cases eq : j = x.length
  · subst j
    simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero,
      List.drop_eq_nil_of_le (Nat.le_of_eq size),List.filter_nil,List.append_nil]
    have path := steps% L.copyValue .. L.copyValue_4 from s
    rw [ite_eq_left (by simp [compared_eq,span.idx,span.len])] at path
    obtain ⟨g,u,le,last,k,x⟩ := h.walk path gas
    exact ⟨g,_,u,le,.frame (Frame.refl.cmp (rs:=[])),last,
      ⟨span.slot.keep k,span.pos,span.size,span.src,span.len,span.idx,span.dest,span.bytes⟩,k,x⟩
  have lt : j < (Variables.chars x).length := by omega
  let base := gas+12*(x.length-(j+1))+2
  obtain ⟨l,r,a,le,fr,hr,idx,val,ka,ea⟩ := read h span lt (base+3)
  obtain ⟨k,rfl⟩ := splitGas l 3
  obtain ⟨g,y,w,more,mem,hy,next,kw,ew⟩ := append hr span (by omega) fr ka idx val k
  obtain ⟨c,rfl⟩ := splitGas g (12*(x.length-(j+1))+2)
  obtain ⟨p,t,u,left,keep,last,final,ku,eu⟩ := loop hy next c
  rw [show gas+12*(x.length-j)+2 = base+3+9 by unfold base;omega,ea,ew,← Nat.add_assoc c,eu]
  refine ⟨p,t,u,by unfold base at le;omega,(Memory.frame fr).trans (mem.trans keep),
    last,?_,ka.trans (kw.trans ku),rfl⟩
  have rem := List.drop_eq_getElem_cons lt
  rw [rem]
  rw [List.append_assoc,←List.filter_append,List.singleton_append] at final
  exact final
termination_by x.length-j

/-! Terminate the filtered page and load either its first byte or the byte after a sign. -/

structure InputAt (s : CPU.State) (j : Nat) (bs : List UInt8) : Prop where
  size : j + bs.length ≤ 255
  data : bytesAt s j (bs ++ [0])
  pos : s.get .X2 = .ofNat 64 j
  head : s.get .X1 = CPU.widen (bs.headD 0)

theorem InputAt.keep (h : InputAt s j bs) (fr : Frame s t rs)
    (a : XReg.X2 ∉ rs := by decide) (b : XReg.X1 ∉ rs := by decide) : InputAt t j bs :=
  ⟨h.size,h.data.same fr.mem,(fr.reg _ a).trans h.pos,(fr.reg _ b).trans h.head⟩

theorem terminate (h : At n textpc%L.valueStart s m)
    (ptr : s.get .X2 = .ofNat 64 j) (small : j < 256) (gas : Nat) :
    ∃ u, At n textpc%L.valueStart_4 (s.write (.ofNat 64 j) 0) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 j) (by rw [BitVec.toNat_ofNat];omega)
  have run := Temps.storeZero (pc := textpc%L.valueStart) data .X25 .X2 (Binary.lowAddress h ptr) ⟨_,mapped⟩
  have same : High.writeByte m.data (.ofNat 64 j) 0 = Machine.transfer m.data (.ofNat 64 j) 0 := by
    unfold Machine.transfer
    rw [small_mask (by omega : j < 65536)];rfl
  rw [same] at run
  have kept := CPU.PreservesUpper.write m.data (.ofNat 64 j) 0
  exact ⟨_,⟨Zero.represents h.rep (data.write _ _) rfl (by decide +kernel),h.area.upper kept⟩,kept,
    Zero.internal gas h.rep run (by decide +kernel) (by exact nofun)⟩

theorem first (h : At n pc s m) (buf : bytesAt s j (bs ++ [0])) (small : j < 256) :
    Mem.loadBytes m.data.dmem (CPU.val m.data .X25 + .ofNat 64 j) 1 = some [bs.headD 0] := by
  have eq : s.read (.ofNat 64 j) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp buf).1
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have mapped := data.mem (.ofNat 64 j) (by rw [BitVec.toNat_ofNat];omega)
  rw [data.values,show s.get .X25 = 0#64 from h.rep.safe.base,BitVec.zero_add]
  rw [CPU.State.read,small_mask (by omega : j < 65536)] at eq
  rw [eq] at mapped
  exact mapped

verify_text L.valueStart_4 .. L.valueStart_4
verify_text L.consumeSign .. L.consumeSign

theorem start (h : At n textpc%L.valueStart s m) (span : Span s m.data i x x.length bs)
    (gas : Nat) :
    ∃ t u, Memory s t ∧ At n textpc%L.valueStart_12 t u ∧
      InputAt t 0 bs ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small : bs.length < 256 := by have := span.size;have := span.slot.short;omega
  obtain ⟨a,ha,ka,ea⟩ := terminate h span.dest small (gas+2)
  let r := s.write (.ofNat 64 bs.length) 0
  let q := r.put .X2 0
  have buf : bytesAt q 0 (bs ++ [0]) := by
    have read : bytesAt r 0 (bs ++ [0]) := by simpa only [Nat.zero_add] using span.bytes.push (by omega) 0
    exact read.same rfl
  obtain ⟨d,hd,kd,ed⟩ := ha.step (textstep%L.valueStart_4 r) (gas+1)
  have front := first hd buf (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at front
  obtain ⟨u,last,k,eq⟩ := hd.assign (Block.byteLoad .X1 .X25 front) gas
  have fr : Frame r (q.put .X1 (CPU.widen (bs.headD 0))) [.X1,.X2] :=
    (Frame.refl.put (by decide)).put (by decide)
  refine ⟨_,u,(Memory.byte _ small _).trans (.frame fr),last,
    ⟨by omega,buf.same rfl,?_,?_⟩,ka.trans (kd.trans k),ea.trans (ed.trans eq)⟩
  all_goals simp [q,get_put]

theorem consume (h : At n textpc%L.consumeSign s m) (input : InputAt s 0 (b :: bs))
    (gas : Nat) :
    ∃ t u, Memory s t ∧ At n textpc%L.valueDigit t u ∧
      InputAt t 1 bs ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let q := s.put .X2 1
  have buf : bytesAt q 1 (bs ++ [0]) := ((bytesAt.cons.mp input.data).2).same rfl
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.consumeSign s) (gas+1)
  have front := first ha buf (by decide)
  obtain ⟨u,last,k,eq⟩ := ha.assign (readFirst .X1 front) gas
  have fr : Frame s (q.put .X1 (CPU.widen (bs.headD 0))) [.X1,.X2] :=
    (Frame.refl.put (by decide)).put (by decide)
  refine ⟨_,u,.frame fr,last,⟨?_,buf.same rfl,?_,?_⟩,ka.trans k,ea.trans eq⟩
  · have := input.size;rw [List.length_cons] at this;omega
  all_goals simp [q,get_put]

end GWBasic.Proofs.Text.Expression.Builtin.Val
