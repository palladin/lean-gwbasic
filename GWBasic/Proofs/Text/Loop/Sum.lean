import GWBasic.Proofs.Text.Loop.Lookup
import GWBasic.Proofs.Text.ReadNumber
import GWBasic.Proofs.Text.Expression.Segment
import GWBasic.Proofs.Interactive.Loop.Test
import GWBasic.Proofs.Text.Loop.Search

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Entry (Frame get_put)
open Entry.Flow (packed)
open Entry.Flow.Stack (Parameters)
open Control.Path (exec more)
open Spec (Value NumericType Counter)
open Kraken.AArch64 (MachineState XReg)
open Entry.Packed (Holds width signWord)
open Entry.Flow.Loop (raw rawBound rawOrder heldMan heldExpo scalarRegs operandsRegs)
open Expression (Path)

variable {w shadow : Spec.Workspace} {u : MachineState} {s t : CPU.State} {dst : Int64} {i : Fin 26}
  {kind : NumericType} {b : UInt8} {c : Counter} {v value : Value} {j : Nat} {initial : Bool}

/-! Read a packed counter, bound, or stride through the numeric branch of the text interpreter's shared readPacked routine. -/

theorem read (pos : s.get .X19 = .ofNat 64 j) (len : s.get .X15 = width v.kind)
    (buf : bytesAt s j (valueBytes (storageValue v))) (fit : j + Entry.Packed.bytes v.kind ≤ 65536)
    (dst : Int64) (cut : Entry.Scan.Extended.region.cut dst = true := by decide +kernel) :
    ∃ t, Path 59 textpc%L.readPacked (s.put .X30 dst.toUInt64.toBitVec) dst t ∧
      Frame s t scalarRegs ∧ Holds t v := by
  obtain ⟨g,t,_,step,fr,_,val⟩ := Entry.Scan.Extended.Packed.readNumber (v:=storageValue v) 0 dst
    (by rw [storageValue_kind];exact fit) (by rw [storageValue_kind];exact len) pos buf
  exact ⟨t,Path.segment step (by omega) cut,fr,(Entry.Conversion.storage _).mp val⟩

theorem scalar (stored : Stored shadow s) (cells : w.vars = shadow.vars)
    (params : Parameters c s j i kind) :
    (w.vars.read c.name).kind = kind ∧
      bytesAt s (slot i kind) (valueBytes (storageValue (w.vars.read c.name))) := by
  rw [cells,params.name]
  have typed := stored.typed i kind
  unfold Interactive.scalar at typed
  rw [storageValue_kind] at typed
  exact ⟨typed,stored.values i kind⟩

/-! Both reads in loopTest use the counter bank width. Integer operands have no stored exponent, so the machine clears both exponent registers. -/

section
open Entry.Flow.Loop.TestBranch.Operands hiding exec more
open Entry.Arithmetic (Second)
open Entry.Arithmetic.Comparison (Right)

theorem operands (params : Parameters c s j i kind)
    (counter : bytesAt s (slot i kind) (valueBytes (storageValue v))) (typed : v.kind = kind)
    (pos : s.get .X2 = .ofNat 64 (slot i kind)) (code : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 < 65536) :
    ∃ t, Path 129 textpc%L.loopTest s textpc%L.loopDirection t ∧
      Frame s t operandsRegs ∧ Second t (raw v) v.negative ∧
      Right t (raw c.bound) ∧ t.get .X23 = signWord c.bound.negative := by
  let a := s.put .X19 (s.get .X2)
  have fa : Frame s a [.X19] := Frame.refl.put (by decide)
  obtain ⟨b,first,fb,val⟩ := read (s:=a) (v:=v) (j:=slot i kind)
    (by simp [a,get_put,pos]) (by rw [typed,fa.reg _ (by decide),code]) (counter.same fa.mem)
    (by rw [typed];have := Entry.Flow.Assignment.slotBound i kind;omega) textpc%L.loopTest_8
  let u := (((b.put .X3 (b.get .X23)).put .X7 (b.get .X14)).put .X16 (b.get .X17)).put .X19 (b.get .X8+8)
  have fu : Frame b u [.X3,.X7,.X16,.X19] := by unfold u;keep_registers
  have all : Frame s u operandsRegs :=
    ((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans (fu.weaken (by decide))
  have addr : u.get .X19 = .ofNat 64 (j+8) := by
    simp [u,get_put,fb.reg _ (by decide : XReg.X8 ∉ scalarRegs),
      fa.reg _ (by decide : XReg.X8 ∉ [XReg.X19]),ptr,BitVec.ofNat_add]
  obtain ⟨d,second,fd,held⟩ := read (v:=c.bound) addr
    (by rw [fu.reg _ (by decide),val.width_eq,typed,params.boundKind])
    (params.bound.same all.mem) (by have := Entry.Packed.size_le c.bound.kind;omega) textpc%L.loopTest_28
  obtain ⟨p,t,spare,third,ft,sg,rhs,sign⟩ := beforeTest (w:=v) held
    (params.boundKind.trans typed.symm)
    (by rw [fd.reg _ (by decide)];simp [u,get_put,val.1])
    (by rw [fd.reg _ (by decide)];simp [u,get_put,heldMan val])
    (fun ne => by rw [fd.reg _ (by decide)];simp [u,get_put,heldExpo val ne]) 0
  refine ⟨t,?_,(all.trans (fd.weaken (by decide))).trans (ft.weaken (by decide)),sg,rhs,sign⟩
  have one := (steps% L.loopTest .. L.loopTest_4 from s).add first
  have two := steps% L.loopTest_8 .. L.loopTest_24 from b
  simp only [get_put,ite_false,reduceCtorEq] at two
  have last : Path 4 textpc%L.loopTest_28 d textpc%L.loopDirection t :=
    Path.segment third (by omega)
  exact ((one.add (two.add second)).add last)

end

/-! Positive and zero strides select greater-than. A negative stride selects less-than. The comparison returns to the loop via the value in X6. -/

section
open Entry.Flow.Loop (relation directionRegs)
open Entry.Arithmetic (Second)
open Entry.Arithmetic.Comparison (Right)

theorem direction (lhs : Second s (raw v) v.negative) (rhs : Right s (raw c.bound))
    (sg : s.get .X23 = signWord c.bound.negative) (same : v.kind = c.bound.kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+15 < 65536)
    (byte : bytesAt s (j+15) [if c.stride.negative then 1 else 0]) :
    ∃ t, Path 32 textpc%L.loopDirection s textpc%L.atomReady t ∧
      Frame s t directionRegs ∧ (t.get .X17 = 0 ↔ Spec.pastLimit v c.bound c.stride = false) := by
  obtain ⟨k,a,_,step,fr,tag⟩ := Entry.Flow.Loop.TestBranch.select (v:=c.stride) ptr fit byte 0
  have first : Path 8 textpc%L.loopDirection s textpc%L.compareValues a := Path.segment step (by omega)
  have x : Entry.Scan.Extended.Arithmetic.Second a (raw v) v.negative :=
    ⟨(fr.reg _ (by decide)).trans lhs.sign,(fr.reg _ (by decide)).trans lhs.expo,
     by rw [fr.reg _ (by decide),lhs.man]⟩
  have y : Entry.Scan.Extended.Arithmetic.Comparison.Right a (raw c.bound) :=
    ⟨(fr.reg _ (by decide)).trans rhs.exponent,by rw [fr.reg _ (by decide),rhs.mantissa]⟩
  have answer : Entry.Scan.Extended.Arithmetic.Comparison.Decision a
      (Entry.Scan.Extended.exec 24 textpc%L.compareValues a) 0
      ((relation c.stride).holds (rawOrder v c.bound)) :=
    Entry.Scan.Extended.Arithmetic.Comparison.compareRaw x y ((fr.reg _ (by decide)).trans sg)
      (rawBound _) (rawBound _) tag (by decide)
  have cond : (relation c.stride).holds (rawOrder v c.bound) = Spec.pastLimit v c.bound c.stride := by
    rw [Entry.Flow.Loop.order _ _ same,Spec.pastLimit,relation]
    split <;> rfl
  rw [cond] at answer
  cases answer with
  | @ok g t left ft val run =>
    have second : Path 24 textpc%L.compareValues a textpc%L.atomReady t := Path.segment run (by omega)
    refine ⟨t,first.add second,(fr.weaken (by decide)).trans (ft.weaken (by decide)),?_⟩
    rw [← BitVec.toNat_inj,val.2.2]
    cases Spec.pastLimit v c.bound c.stride <;> decide

end

/-! The initial and subsequent limit tests share the same instructions. An exhausted loop at entry increments once. Exhaustion at NEXT pops the frame. -/

section
open Entry.Flow.Loop (testRegs)
open Entry.Flow.Loop.TestBranch (Phase resultPC)

theorem special (mode : s.get .X6 = 63997 ∨ s.get .X6 = 63998 ∨ s.get .X6 = 63999) :
    ∃ t, Path 7 textpc%L.atomEnd s textpc%L.incremented t ∧ Frame s t [.X0] := by
  obtain ⟨t,path,fr⟩ := Entry.Flow.Loop.TestBranch.special mode 0
  exact ⟨t,Path.ofZero path,fr⟩

theorem test (params : Parameters c s j i kind)
    (counter : bytesAt s (slot i kind) (valueBytes (storageValue v))) (typed : v.kind = kind)
    (pos : s.get .X2 = .ofNat 64 (slot i kind)) (code : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 < 65536) (mode : Phase s initial) :
    ∃ t, Path 176 textpc%L.loopTest s (resultPC initial (Spec.pastLimit v c.bound c.stride)) t ∧
      Frame s t testRegs := by
  obtain ⟨a,step,fa,lhs,rhs,sg⟩ := operands params counter typed pos code ptr fit
  obtain ⟨b,run,fb,cmp⟩ := direction (c:=c) lhs rhs sg (typed.trans params.boundKind.symm)
    ((fa.reg _ (by decide)).trans ptr) (by omega) (params.sign.same fa.mem)
  have f : Frame s b testRegs := (fa.weaken (by decide)).trans (fb.weaken (by decide))
  have p := (f.reg .X6 (by decide)).trans mode
  obtain ⟨d,back,fd⟩ := special (s:=b) (by rw [p];cases initial <;> simp)
  obtain ⟨g,t,_,path,ft⟩ := Entry.Flow.Loop.TestBranch.result (initial:=initial)
    (done:=Spec.pastLimit v c.bound c.stride) ((fd.reg _ (by decide)).trans p)
    (by rw [fd.reg _ (by decide)];exact cmp) 0
  have final : Path 8 textpc%L.incremented d (resultPC initial (Spec.pastLimit v c.bound c.stride)) t :=
    Path.segment path (by omega) (by cases initial <;> cases Spec.pastLimit v c.bound c.stride <;> decide +kernel)
  exact ⟨t,((step.add run).add back).add final,f.trans ((fd.trans ft).weaken (by decide))⟩

end

/-! Read the saved STEP, then load the current variable. A BASIC statement in the loop may have changed the counter since the last test. -/

open Entry.Flow.Loop (addRegs add)
open Entry.Scan.Extended.Arithmetic (Done)
open Entry.Arithmetic (Other)

verify_text L.increment .. L.increment_52

private theorem loadStep (params : Parameters c s j i kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 < 65536) :
    ∃ t, Path 64 textpc%L.increment s textpc%L.increment_20 t ∧
      Frame s t (.X15 :: scalarRegs) ∧ Holds t c.stride := by
  let a := (((s.put .X0 (.ofNat 64 (j+1))).put .X27 (.ofNat 64 (j+1))).put .X15
    (width kind)).put .X19 (.ofNat 64 (j+16))
  have fa : Frame s a [.X0,.X27,.X15,.X19] := by unfold a;keep_registers
  obtain ⟨t,path,ft,out⟩ := read (v:=c.stride) (s:=a) (j:=j+16)
    (by simp [a,get_put]) (by simp [a,get_put,params.stepKind]) (params.stride.same fa.mem)
    (by have := Entry.Packed.size_le c.stride.kind;omega) textpc%L.increment_20
  have one : s.get .X8+1 = .ofNat 64 (j+1) := by rw [ptr,BitVec.ofNat_add];rfl
  have after : s.get .X8+16 = .ofNat 64 (j+16) := by rw [ptr,BitVec.ofNat_add];rfl
  have w : CPU.widen (Entry.Packed.bytes kind).toUInt8 = width kind := by cases kind <;> rfl
  have first := steps% L.increment .. L.increment_16 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,one,after,Entry.read_put,
    small_mask (by omega : j+1 < 65536),(bytesAt.cons.mp params.width).1,w] at first
  exact ⟨t,first.add path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),out⟩

theorem prepare (params : Parameters c s j i kind)
    (counter : bytesAt s (slot i kind) (valueBytes (storageValue v))) (typed : v.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (ptr : s.get .X8 = .ofNat 64 j)
    (fit : j+24 < 65536) :
    ∃ t, Path 132 textpc%L.increment s textpc%L.sumTypes t ∧ Frame s t addRegs ∧ t.get .X6 = 63999 ∧
      ∀ budget, Done t (Entry.Scan.Extended.exec (budget+1778) textpc%L.sumTypes t) budget (Value.binary .plus v c.stride) := by
  obtain ⟨b,first,fb,val⟩ := loadStep params ptr fit
  let a := (((b.put .X3 (b.get .X23)).put .X5 (b.get .X15)).put .X7 (b.get .X14)).put .X16 (b.get .X17)
  let u := a.put .X19 (b.get .X2)
  have fu : Frame b u [.X3,.X5,.X7,.X16,.X19] := by unfold u a;keep_registers
  have moved : Other u c.stride := (Entry.Flow.Loop.move val).frame (Frame.refl.put (by decide) : Frame a u [.X19])
  obtain ⟨d,second,fd,held⟩ := read (v:=v) (j:=slot i kind) (s:=u)
    (by simp [u,get_put,fb.reg _ (by decide : XReg.X2 ∉ .X15 :: scalarRegs),dest])
    (by rw [fu.reg _ (by decide),val.width_eq,params.stepKind,typed])
    (counter.same (fu.mem.trans fb.mem))
    (by rw [typed];have := Entry.Flow.Assignment.slotBound i kind;omega) textpc%L.increment_44
  let t := (d.put .X8 43).put .X6 63999
  have ft : Frame d t [.X8,.X6] := by unfold t;keep_registers
  have all : Frame s t addRegs :=
    (((fb.weaken (by decide)).trans (fu.weaken (by decide))).trans (fd.weaken (by decide))).trans
      (ft.weaken (by decide))
  have mid := steps% L.increment_20 .. L.increment_40 from b
  simp only [get_put,ite_false,reduceCtorEq] at mid
  have last := steps% L.increment_44 .. L.increment_52 from d
  exact ⟨t,((first.add mid).add second).add last,all,by simp [t,get_put],
    fun _ => Entry.Scan.Extended.Arithmetic.reduce (held.frame ft) ((moved.frame fd).frame ft)
      (by simp [t,get_put];rfl) (Nat.le_refl _)⟩

end GWBasic.Proofs.Text.Loop
