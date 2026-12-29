import GWBasic.Proofs.Interactive.Input.Retry
import GWBasic.Proofs.Interactive.Conversion.Negate

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value)
open Packed

variable {m t : CPU.State} {gas budget : Nat} {v : Value} {rs : List XReg} {sign : Bool}

abbrev Reply (stop : Nat) (xs : Code) (m : CPU.State) := Buffer stop xs m 65536
abbrev At (stop : Nat) (xs : Code) (m : CPU.State) := Cursor stop xs m 65536

abbrev atomRegs : List XReg := [.X0,.X1,.X4,.X8,.X14,.X15,.X17,.X19,.X20,.X21,.X22,.X23,.X27,.X30]
abbrev fieldRegs : List XReg := .X5 :: atomRegs

def passId (m : CPU.State) := m.get .X6 = 63995 ∨ m.get .X6 = 63996

theorem passKeep (h : passId m) (fr : Frame m t rs)
    (ok : XReg.X6 ∉ rs := by decide) : passId t := by
  unfold passId at *
  rwa [fr.reg _ ok]

verify_pc L.atomEnd .. L.atomEnd_8
verify_pc L.specialResult .. L.specialResult_8
verify_pc L.inputMagnitude .. L.inputMagnitude_12

private theorem special (pass : passId m) (gas : Nat) :
    ∃ t, exec (gas+6) pc%L.atomEnd m = exec gas pc%L.inputMagnitude t ∧
      Frame m t [.X0] := by
  execute_pc L.atomEnd .. L.atomEnd_8
  rw [ite_eq_left (by rcases pass with h|h <;> simp [compared_ge,get_put,h])]
  execute_pc L.specialResult .. L.specialResult_8
  rw [ite_eq_left (by rcases pass with h|h <;> simp [compared_ge,get_compared,get_put,h])]
  refine ⟨_,rfl,?_⟩
  keep_registers

def signed (neg : Bool) (v : Value) := if neg then v.negate else v

theorem magnitude (pass : passId m) (val : Holds m v)
    (neg : m.get .X5 = if sign then 1 else 0) (lo : budget+375 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.inputMagnitude m = exec g pc%L.inputValue t ∧
      Frame m t (.X5 :: Conversion.negRegs) ∧ Holds t (signed sign v) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  execute_pc L.inputMagnitude .. L.inputMagnitude_4
  let a := compared m .X5 0
  have fa : Frame m a (.X5 :: Conversion.negRegs) := Frame.refl.cmp
  cases sign with
  | false =>
    rw [ite_eq_left (by simp [compared_eq,neg])]
    exact ⟨j,a,by omega,rfl,fa,val.frame (Frame.refl.cmp : Frame m a [])⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq,neg])]
    obtain ⟨k,rfl⟩ := splitGas j 2
    execute_pc L.inputMagnitude_8 .. L.inputMagnitude_12
    let b := a.put .X5 0
    have fb : Frame m b [.X5] := Frame.refl.cmp.put (by decide)
    obtain ⟨i,rfl⟩ := splitGas k 363
    obtain ⟨g,c,left,step,fc,held⟩ := Conversion.negate (val.frame fb) i
    obtain ⟨l,rfl⟩ := splitGas g 6
    obtain ⟨u,run,fu⟩ := special (passKeep (passKeep pass fb) fc) l
    obtain ⟨n,rfl⟩ := splitGas l 2
    rw [step,run]
    execute_pc L.inputMagnitude .. L.inputMagnitude_4
    have zero : u.get .X5 = 0 := by
      rw [fu.reg _ (by decide),fc.reg _ (by decide)]
      simp [b,get_put]
    rw [ite_eq_left (by simp [compared_eq,zero])]
    refine ⟨n,_,by omega,rfl,?_,(held.frame fu).frame (Frame.refl.cmp : Frame u (compared u .X5 0) [])⟩
    exact (((fb.weaken (by decide)).trans (fc.weaken (by decide))).trans (fu.weaken (by decide))).cmp

theorem endAtom (pass : passId m) (val : Holds m v)
    (neg : m.get .X5 = if sign then 1 else 0) (lo : budget+381 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.atomEnd m = exec g pc%L.inputValue t ∧
      Frame m t (.X5 :: Conversion.negRegs) ∧ Holds t (signed sign v) := by
  obtain ⟨k,rfl⟩ := splitGas gas 6
  obtain ⟨a,step,fr⟩ := special pass k
  obtain ⟨g,t,left,run,ft,held⟩ := magnitude (passKeep pass fr) (val.frame fr)
    ((fr.reg _ (by decide)).trans neg) (by omega : budget+375 ≤ k)
  exact ⟨g,t,left,step.trans run,(fr.weaken (by decide)).trans ft,held⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Input
