import GWBasic.Proofs.Interactive.Loop.Order
import GWBasic.Proofs.Interactive.Loop.Region
import GWBasic.Proofs.Interactive.Control.FrameSize

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Value Counter)
open Packed Arithmetic
open Arithmetic.Comparison

variable {m : CPU.State} {gas budget : Nat} {v : Value} {c : Counter} {i : Nat}

variable {neg : Bool} {rel : Spec.Relation}

def relation (v : Value) : Spec.Relation := if v.negative then .lt else .gt

both_images_in TestBranch

verify_pc L.loopDirection .. L.loopDirection_28

theorem select (ptr : m.get .X8 = .ofNat 64 i) (fit : i+15 < 65536)
    (byte : bytesAt m (i+15) [if v.negative then 1 else 0]) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.loopDirection m = exec g pc%L.compareValues t ∧
      Frame m t [.X0,.X5,.X27] ∧ t.get .X5 = Expression.opWord (.test (relation v)) := by
  have pos : m.get .X8+15 = .ofNat 64 (i+15) := by rw [ptr,BitVec.ofNat_add]; rfl
  loop_pc L.loopDirection .. L.loopDirection_20
  simp only [get_put,ite_true,reduceCtorEq,ite_false,read_put,pos,small_mask fit,
    (bytesAt.cons.mp byte).1,compared_eq]
  unfold relation
  cases v.negative
  · rw [ite_eq_left (by decide)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared]; rfl
  rw [ite_eq_right (by decide)]
  loop_pc L.loopDirection_24 .. L.loopDirection_28
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  simp [get_put]; rfl

end_images

abbrev directionRegs := [XReg.X0,.X5,.X14,.X15,.X17,.X23,.X27]

theorem direction (lhs : Second m (raw v) v.negative) (rhs : Right m (raw c.bound))
    (sg : m.get .X23 = signWord c.bound.negative) (same : v.kind = c.bound.kind)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+15 < 65536)
    (byte : bytesAt m (i+15) [if c.stride.negative then 1 else 0])
    (lo : budget+32 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.loopDirection m = exec g pc%L.atomReady t ∧
      Frame m t directionRegs ∧ (t.get .X17 = 0 ↔ Spec.pastLimit v c.bound c.stride = false) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨k,a,left,step,fr,tag⟩ := select (v := c.stride) ptr fit byte j
  have x : Second a (raw v) v.negative :=
    ⟨(fr.reg _ (by decide)).trans lhs.sign,(fr.reg _ (by decide)).trans lhs.expo,
     by rw [fr.reg _ (by decide),lhs.man]⟩
  have y : Right a (raw c.bound) :=
    ⟨(fr.reg _ (by decide)).trans rhs.exponent,by rw [fr.reg _ (by decide),rhs.mantissa]⟩
  have result : Arithmetic.Comparison.Decision a (exec k pc%L.compareValues a) budget
      ((relation c.stride).holds (rawOrder v c.bound)) :=
    compareRaw x y ((fr.reg _ (by decide)).trans sg) (rawBound _) (rawBound _) tag (by omega)
  have cond : (relation c.stride).holds (rawOrder v c.bound) = Spec.pastLimit v c.bound c.stride := by
    rw [order _ _ same,Spec.pastLimit,relation]
    split <;> rfl
  rw [cond] at result
  cases result with
  | @ok g t left ft val run =>
    refine ⟨g,t,left,step.trans run,(fr.weaken (by decide)).trans (ft.weaken (by decide)),?_⟩
    rw [← BitVec.toNat_inj,val.2.2]
    cases Spec.pastLimit v c.bound c.stride <;> decide

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
