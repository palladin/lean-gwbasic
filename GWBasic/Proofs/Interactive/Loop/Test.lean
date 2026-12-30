import GWBasic.Proofs.Interactive.Loop.Load
import GWBasic.Proofs.Interactive.Control.Restore

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Packed Arithmetic
open Spec (NumericType Counter)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas budget : Nat} {c : Counter}
  {i : Nat} {j : Fin 26} {kind : NumericType}

both_images_in TestBranch

verify_pc L.atomReady .. L.atomReady_8
verify_pc L.specialResult .. L.specialResult_12
verify_pc L.incremented .. L.incremented_8
verify_pc L.loopResult .. L.loopResult_16

abbrev Phase (m : CPU.State) (initial : Bool) :=
  m.get .X6 = if initial then 63997 else 63998

theorem special (mode : m.get .X6 = 63997 ∨ m.get .X6 = 63998 ∨ m.get .X6 = 63999)
    (gas : Nat) :
    ∃ t, exec (gas+7) pc%L.atomReady m = exec gas pc%L.incremented t ∧ Frame m t [.X0] := by
  loop_pc L.atomReady .. L.atomReady_8
  rw [ite_eq_left (by rcases mode with h|h|h <;> simp [compared_ge,get_put,h])]
  loop_pc L.specialResult .. L.specialResult_8
  rw [ite_eq_right (by rcases mode with h|h|h <;> simp [compared_ge,get_put,get_compared,h]),
    more (step%L.specialResult_12 _)]
  refine ⟨_,rfl,?_⟩
  keep_registers

variable {initial done : Bool}

def resultPC (initial done : Bool) : Int64 :=
  if done then if initial then pc%L.increment else pc%L.loopResult_20 else pc%L.resumeFrame

theorem result (mode : Phase m initial) (zero : m.get .X17 = 0 ↔ done = false)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.incremented m = exec g (resultPC initial done) t ∧
      Frame m t [.X0] := by
  loop_pc L.incremented .. L.incremented_8
  rw [ite_eq_left (by cases initial <;> simp [compared_eq,get_put,mode,BitVec.shiftLeft_zero])]
  loop_pc L.loopResult .. L.loopResult_4
  simp only [compared_eq,get_compared,get_put,reduceCtorEq,ite_false,beq_iff_eq,
    zero,resultPC]
  cases done with
  | false =>
    rw [ite_eq_left rfl]
    refine ⟨_,_,by omega,rfl,?_⟩
    keep_registers
  | true =>
    rw [ite_eq_right (by decide)]
    loop_pc L.loopResult_8 .. L.loopResult_16
    cases initial <;> simp only [compared_eq,get_put,get_compared,mode,ite_true,reduceCtorEq,
      ite_false,BitVec.shiftLeft_zero] <;> refine ⟨_,_,by omega,rfl,?_⟩ <;> keep_registers

end_images

verify_pc L.resumeFrame .. L.resumeFrame_4

abbrev testRegs : List XReg := [.X0,.X3,.X5,.X7,.X14,.X15,.X16,.X17,.X19,.X20,.X21,.X22,.X23,.X27,.X30]

/-- Initial tests of already exhausted loops enter the increment path.
Later exhausted tests discard the frame. Both continue at the saved
statement if the value is still within the limit. -/
theorem test (st : Stored s.work m) (params : Stack.Parameters c m i j kind)
    (pos : m.get .X2 = .ofNat 64 (slot j kind)) (code : m.get .X15 = width kind)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+24 < 65536) (mode : Phase m initial)
    (lo : budget+172 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.loopTest m = exec g
      (resultPC initial (Spec.pastLimit (counterValue s c) c.bound c.stride)) t ∧
      Frame m t testRegs := by
  obtain ⟨a,u,left,first,fu,lhs,rhs,sg⟩ := operands (s := s) st params pos code ptr fit
    (by omega : budget+15+32+125 ≤ gas)
  obtain ⟨b,v,low,second,fv,cmp⟩ := direction (c := c) lhs rhs sg
    ((variableKind st params).trans params.boundKind.symm) ((fu.reg _ (by decide)).trans ptr)
    (by omega) (params.sign.same fu.mem) left
  obtain ⟨k,rfl⟩ := splitGas b 7
  have f : Frame m v testRegs := (fu.weaken (by decide)).trans (fv.weaken (by decide))
  have p := (f.reg .X6 (by decide)).trans mode
  obtain ⟨w,third,fw⟩ := special (by rw [p]; cases initial <;> simp : v.get .X6 = 63997 ∨
    v.get .X6 = 63998 ∨ v.get .X6 = 63999) k
  obtain ⟨l,rfl⟩ := splitGas k 8
  obtain ⟨g,t,last,fourth,ft⟩ := result (initial := initial) ((fw.reg _ (by decide)).trans p)
    (by rw [fw.reg _ (by decide)]; exact cmp :
      w.get .X17 = 0 ↔ Spec.pastLimit (counterValue s c) c.bound c.stride = false) l
  exact ⟨g,t,by omega,first.trans (second.trans (third.trans fourth)),
    (f.trans (fw.weaken (by decide))).trans (ft.weaken (by decide))⟩

theorem resume {loc} (act : Active s loc m) (saved : Stack.Saved s.work.lines p m i)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+7 < 65536) (lo : 66031 ≤ gas) :
    Sim (Spec.advance .terminal s p) (exec gas pc%L.resumeFrame m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,stop,ys,left,step,h,place,cur,edge,src,_⟩ :=
    Stack.restore act saved ptr fit pc%L.resumeFrame_4 (by omega : 66001+29 ≤ k)
  change exec k _ (m.put .X30 pc%L.resumeFrame_4) = _ at step
  obtain ⟨l,rfl⟩ := splitGas g 1
  rw [more (step%L.resumeFrame _),step,more (step%L.resumeFrame_4 _)]
  exact afterStatement h place src cur edge (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
