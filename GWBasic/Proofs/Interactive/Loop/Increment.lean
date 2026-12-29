import GWBasic.Proofs.Interactive.Loop.Test
import GWBasic.Proofs.Interactive.Addition.Reduce

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Value NumericType Counter)
open Packed Arithmetic

variable {s : Spec.State} {m : CPU.State} {gas budget : Nat} {v : Value} {c : Counter} {i : Nat}
  {j : Fin 26} {kind : NumericType}

verify_pc L.increment .. L.increment_52

private theorem loadStep (params : Stack.Parameters c m i j kind)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+24 < 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+57+5) pc%L.increment m = exec g pc%L.increment_20 t ∧
      Frame m t (.X15 :: scalarRegs) ∧ Holds t c.stride := by
  let a := (((m.put .X0 (.ofNat 64 (i+1))).put .X27 (.ofNat 64 (i+1))).put .X15
    (width kind)).put .X19 (.ofNat 64 (i+16))
  have fa : Frame m a [.X0,.X27,.X15,.X19] := by unfold a; keep_registers
  obtain ⟨g,t,left,step,ft,out⟩ := read (v := c.stride) (m := a) (i := i+16)
    (by simp [a,get_put]) (by simp [a,get_put,params.stepKind]) (params.stride.same fa.mem)
    (by have := Packed.size_le c.stride.kind; omega) pc%L.increment_20 gas
  have one : m.get .X8+1 = .ofNat 64 (i+1) := by rw [ptr,BitVec.ofNat_add]; rfl
  have after : m.get .X8+16 = .ofNat 64 (i+16) := by rw [ptr,BitVec.ofNat_add]; rfl
  have w : CPU.widen (bytes kind).toUInt8 = width kind := by cases kind <;> rfl
  refine ⟨g,t,left,?_,(fa.weaken (by decide)).trans (ft.weaken (by decide)),out⟩
  execute_pc L.increment .. L.increment_16
  simp only [get_put,ite_true,reduceCtorEq,ite_false,one,after,read_put,
    small_mask (by omega : i+1 < 65536),(bytesAt.cons.mp params.width).1,w]
  exact step

abbrev addRegs : List XReg := .X6 :: Arithmetic.regs

private theorem move (h : Holds m v) :
    Other ((((m.put .X3 (m.get .X23)).put .X5 (m.get .X15)).put .X7 (m.get .X14)).put .X16
      (m.get .X17)) v := by
  refine ⟨by simp [get_put,h.1],by simp [get_put,h.width_eq],?_,?_⟩
  · intro non
    have e := heldExpo h non
    cases v <;> first | contradiction | simpa [get_put,raw] using e
  have man := heldMan h
  cases v <;> simpa [get_put,raw,significand] using man

/-- Fetch STEP from the frame, then read the current value of the
variable. The loop body may have changed it. -/
theorem increment (st : Stored s.work m) (params : Stack.Parameters c m i j kind)
    (pos : m.get .X2 = .ofNat 64 (slot j kind)) (ptr : m.get .X8 = .ofNat 64 i)
    (fit : i+24 < 65536) (lo : budget+1906 ≤ gas) :
    ∃ g t, budget ≤ g ∧ Frame m t addRegs ∧ t.get .X6 = 63999 ∧
      Done t (exec gas pc%L.increment m) g (Value.binary .plus (counterValue s c) c.stride) := by
  obtain ⟨l,rfl⟩ : ∃ l, gas = l+57+5 := ⟨gas-62,by omega⟩
  obtain ⟨g,b,left,first,fb,val⟩ := loadStep params ptr fit l
  obtain ⟨k,rfl⟩ : ∃ k, g = k+57+6 := ⟨g-63,by omega⟩
  let a := (((b.put .X3 (b.get .X23)).put .X5 (b.get .X15)).put .X7 (b.get .X14)).put .X16 (b.get .X17)
  let u := a.put .X19 (b.get .X2)
  have fu : Frame b u [.X3,.X5,.X7,.X16,.X19] := by unfold u a; keep_registers
  have moved : Other u c.stride := (move val).frame (Frame.refl.put (by decide) : Frame a u [.X19])
  have widthEq := variableKind st params
  obtain ⟨z,d,fuel,second,fd,held⟩ := read (v := counterValue s c) (i := slot j kind) (m := u)
    (by simp [u,get_put,fb.reg _ (by decide : XReg.X2 ∉ .X15 :: scalarRegs),pos])
    (by rw [fu.reg _ (by decide),val.width_eq,params.stepKind,widthEq])
    (by rw [counterValue,params.name]; exact (st.values j kind).same (fu.mem.trans fb.mem))
    (by rw [widthEq]; have := Assignment.slotBound j kind; omega) pc%L.increment_44 k
  obtain ⟨p,rfl⟩ := splitGas z 3
  let t := (d.put .X8 43).put .X6 63999
  have ft : Frame d t [.X8,.X6] := by unfold t; keep_registers
  have all : Frame m t addRegs :=
    (((fb.weaken (by decide)).trans (fu.weaken (by decide))).trans (fd.weaken (by decide))).trans
      (ft.weaken (by decide))
  refine ⟨budget,t,Nat.le_refl _,all,by simp [t,get_put],?_⟩
  change exec _ _ (u.put .X30 pc%L.increment_44) = _ at second
  rw [first]
  execute_pc L.increment_20 .. L.increment_40
  simp only [get_put,ite_false,reduceCtorEq]
  rw [second]
  execute_pc L.increment_44 .. L.increment_52
  exact Arithmetic.reduce (held.frame ft) ((moved.frame fd).frame ft)
    (by simp [t,get_put]; rfl) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
