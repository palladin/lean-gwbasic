import GWBasic.Proofs.Interactive.Loop.Direction
import GWBasic.Proofs.Interactive.Assignment.Memory

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Value NumericType Counter)
open Packed Arithmetic
open Arithmetic.Comparison

variable {s : Spec.State} {m t : CPU.State} {gas budget : Nat} {v : Value} {c : Counter} {i : Nat}
  {j : Fin 26} {kind : NumericType} {w : Value} {rs : List XReg}

abbrev scalarRegs : List XReg := .X30 :: loadRegs

theorem read (pos : m.get .X19 = .ofNat 64 i) (code : m.get .X15 = width v.kind)
    (bytesAtSlot : bytesAt m i (valueBytes (storageValue v))) (fit : i+bytes v.kind ≤ 65536)
    (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+57) pc%L.readPacked (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame m t scalarRegs ∧ Holds t v := by
  obtain ⟨g,t,left,run,fr,_,val⟩ := Packed.readCall gas pc (v := storageValue v)
    (by rw [storageValue_kind]; exact fit) (by rw [storageValue_kind]; exact code) pos bytesAtSlot
  exact ⟨g,t,left,segment_exec run,fr,(Conversion.storage _).mp val⟩

abbrev counterValue (s : Spec.State) (c : Counter) := s.work.vars.read c.name

theorem variableKind (st : Stored s.work m) (params : Stack.Parameters c m i j kind) :
    (counterValue s c).kind = kind := by
  have eq := st.typed j kind
  unfold scalar at eq
  rw [storageValue_kind] at eq
  rw [counterValue,params.name]; exact eq

theorem readCounter (st : Stored s.work m) (params : Stack.Parameters c m i j kind)
    (pos : m.get .X19 = .ofNat 64 (slot j kind)) (code : m.get .X15 = width kind)
    (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+57) pc%L.readPacked (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame m t scalarRegs ∧ Holds t (counterValue s c) := by
  apply read pos (by rw [variableKind st params]; exact code) _ _ pc gas
  · rw [counterValue,params.name]; exact st.values j kind
  rw [variableKind st params]
  have := Assignment.slotBound j kind
  omega

theorem heldMan (h : Holds m v) : (m.get .X17).toNat = (raw v).m := by
  cases v with
  | integer => exact h.2.2
  | single | double => exact h.2.mantissa

theorem heldExpo (h : Holds m v) (notInt : v.kind ≠ .integer) :
    m.get .X14 = .ofInt 64 (raw v).e := by
  cases v with
  | integer => exact False.elim (notInt rfl)
  | single | double => exact h.2.exponent

theorem keepParams (h : Stack.Parameters c m i j kind) (fr : Frame m t rs) :
    Stack.Parameters c t i j kind :=
  ⟨h.name,h.narrow,h.boundKind,h.stepKind,h.width.same fr.mem,h.bound.same fr.mem,
    h.sign.same fr.mem,h.stride.same fr.mem⟩

abbrev operandsRegs : List XReg := [.X3,.X7,.X16] ++ scalarRegs

both_images_in TestBranch.Operands

verify_pc L.loopTest .. L.loopTest_40

/-- Load the current value and limit using the same scalar width.
An integer has no MBF exponent, so both exponent registers are reset. -/
theorem beforeTest (h : Holds m v) (kindEq : v.kind = w.kind)
    (sg : m.get .X3 = signWord w.negative)
    (man : (m.get .X16).toNat = (raw w).m)
    (exp : w.kind ≠ .integer → m.get .X7 = .ofInt 64 (raw w).e) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.loopTest_28 m = exec g pc%L.loopDirection t ∧
      Frame m t [.X7,.X14] ∧ Second t (raw w) w.negative ∧ Right t (raw v) ∧
      t.get .X23 = signWord v.negative := by
  have test : m.get .X15 = 2#64 ↔ w.kind = .integer := by
    rw [h.width_eq,kindEq]; cases w.kind <;> decide
  loop_pc L.loopTest_28 .. L.loopTest_32
  by_cases int : w.kind = .integer
  · rw [ite_eq_right (by simp [compared_eq,test,int])]
    loop_pc L.loopTest_36 .. L.loopTest_40
    have zero (u : Value) (z : u.kind = .integer) : (raw u).e = 0 := by
      cases u <;> first | rfl | contradiction
    refine ⟨_,_,by omega,rfl,?_,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,sg,man,zero w int,zero v (kindEq.trans int),heldMan h,h.1]
  rw [ite_eq_left (by simp [compared_eq,test,int])]
  refine ⟨_,_,by omega,rfl,Frame.refl.cmp,⟨sg,exp int,man⟩,
    ⟨heldExpo (m := m) h (by rwa [kindEq]),heldMan (m := m) h⟩,h.1⟩

end_images

theorem operands (st : Stored s.work m) (params : Stack.Parameters c m i j kind)
    (pos : m.get .X2 = .ofNat 64 (slot j kind)) (code : m.get .X15 = width kind)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+24 < 65536) (lo : budget+125 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.loopTest m = exec g pc%L.loopDirection t ∧
      Frame m t operandsRegs ∧ Second t (raw (counterValue s c)) (counterValue s c).negative ∧
      Right t (raw c.bound) ∧ t.get .X23 = signWord c.bound.negative := by
  obtain ⟨l,rfl⟩ : ∃ l, gas = l+57+2 := ⟨gas-59,by omega⟩
  let a := m.put .X19 (m.get .X2)
  have fa : Frame m a [.X19] := Frame.refl.put (by decide)
  have widthEq := variableKind st params
  obtain ⟨g,b,left,first,fb,val⟩ := read (v := counterValue s c) (i := slot j kind) (m := a)
    (by simp [a,get_put,pos]) (by rw [widthEq,fa.reg _ (by decide),code])
    (by rw [counterValue,params.name]; exact (st.values j kind).same fa.mem)
    (by rw [widthEq]; have := Assignment.slotBound j kind; omega) pc%L.loopTest_8 l
  obtain ⟨k,rfl⟩ : ∃ k, g = k+57+5 := ⟨g-62,by omega⟩
  let u := (((b.put .X3 (b.get .X23)).put .X7 (b.get .X14)).put .X16 (b.get .X17)).put .X19 (b.get .X8+8)
  have fu : Frame b u [.X3,.X7,.X16,.X19] := by unfold u; keep_registers
  have all : Frame m u operandsRegs :=
    ((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans (fu.weaken (by decide))
  have addr : u.get .X19 = .ofNat 64 (i+8) := by
    simp [u,get_put,fb.reg _ (by decide : XReg.X8 ∉ scalarRegs),
      fa.reg _ (by decide : XReg.X8 ∉ [XReg.X19]),ptr,BitVec.ofNat_add]
  obtain ⟨z,d,fuel,second,fd,held⟩ := read (v := c.bound) addr
    (by rw [fu.reg _ (by decide),val.width_eq,widthEq,params.boundKind])
    (params.bound.same all.mem) (by have := Packed.size_le c.bound.kind; omega) pc%L.loopTest_28 k
  obtain ⟨n,rfl⟩ := splitGas z 4
  obtain ⟨p,t,spare,third,ft,sg,rhs,sign⟩ := beforeTest (w := counterValue s c) held
    (params.boundKind.trans widthEq.symm)
    (by rw [fd.reg _ (by decide)]; simp [u,get_put,val.1])
    (by rw [fd.reg _ (by decide)]; simp [u,get_put,heldMan val])
    (fun ne => by rw [fd.reg _ (by decide)]; simp [u,get_put,heldExpo val ne]) n
  change exec _ _ (a.put .X30 pc%L.loopTest_8) = _ at first
  change exec _ _ (u.put .X30 pc%L.loopTest_28) = _ at second
  refine ⟨p,t,by omega,?_,(all.trans (fd.weaken (by decide))).trans (ft.weaken (by decide)),sg,rhs,sign⟩
  execute_pc L.loopTest .. L.loopTest_4
  rw [first]
  execute_pc L.loopTest_8 .. L.loopTest_24
  simp only [get_put,ite_false,reduceCtorEq]
  rw [second,third]

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
