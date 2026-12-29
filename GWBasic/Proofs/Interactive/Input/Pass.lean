import GWBasic.Proofs.Interactive.Input.Commit

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code targets)
open Packed

variable {m t : CPU.State} {gas stop : Nat} {xs ys : Code} {rs : List XReg} {req : Spec.Request}

verify_pc L.inputPass .. L.inputPass_28

theorem TargetsAt.keep (h : TargetsAt req stop xs m) (fr : Frame m t rs) :
    TargetsAt req stop xs t :=
  ⟨h.buf.keep fr.mem,h.reach,h.ptr.same fr.mem,h.names,h.rest⟩

theorem Answer.keep (h : Answer ys m) (fr : Frame m t rs) : Answer ys t :=
  ⟨h.src,h.bytes.same fr.mem⟩

private theorem answerSize (h : Answer ys m) : size ys ≤ 1275 :=
  Nat.le_trans (packedWeight ys) (Nat.mul_le_mul_left 5 (sourceWeight h.src))

theorem enough (targets : TargetsAt req stop xs m) (data : Answer ys m) :
    allowance xs ys ≤ 430000 := by
  have wt : weight xs ≤ 255 := targets.reach.bound
  have := targets.buf.bound
  have := answerSize data
  unfold allowance cost
  omega

set_option maxHeartbeats 800000 in
private theorem beginPass (targets : TargetsAt req stop xs m) (data : Answer ys m) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.inputPass m = exec gas pc%L.inputField t ∧
      Frame m t [.X0,.X3,.X4,.X27] ∧ PairAt stop (63240+size ys) xs ys t := by
  let a := address stop xs
  have fit : a < 65536 := targets.buf.fits
  have join : CPU.widen a.toUInt8 + (CPU.widen (a/256).toUInt8 <<< 8) = .ofNat 64 a := by
    simpa only [Nat.shiftRight_eq_div_pow] using (Store.header (n := a) (by omega))
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp targets.ptr
  have hi := (bytesAt.cons.mp tail).1
  change m.read 896 = a.toUInt8 at lo
  change m.read 897 = (a/256).toUInt8 at hi
  execute_pc L.inputPass .. L.inputPass_28
  simp only [get_put,ite_true,reduceCtorEq,ite_false,read_put,
    show mask 896 = 896 from rfl,show mask 897 = 897 from rfl,lo,hi,join]
  have short := answerSize data
  have buf : Reply (63240+size ys) ys m :=
    ⟨Store.source_ok data.src,by omega,by omega,by omega,by rw [address,Nat.add_sub_cancel]; exact data.bytes,by intros; omega⟩
  let t := (((((((m.put .X0 896).put .X27 896).put .X3 (CPU.widen a.toUInt8)).put .X0 897).put
    .X27 897).put .X0 (CPU.widen (a/256).toUInt8)).put .X3 (.ofNat 64 a)).put .X4 63240
  have fr : Frame m t [.X0,.X3,.X4,.X27] := by unfold t; keep_registers
  refine ⟨t,rfl,fr,targets.buf.keep fr.mem,buf.keep fr.mem,?_,?_⟩
  · simp [t,get_put,a]
  · simp [t,get_put,address]

private theorem beginWrite (mode : m.get .X6 = 63995) (gas : Nat) :
    ∃ t, exec (gas+5) pc%L.lastField_8 m = exec gas pc%L.inputPass t ∧
      Frame m t [.X0,.X6] ∧ t.get .X6 = 63996 := by
  execute_pc L.lastField_8 .. L.lastField_16
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,mode]
  rw [ite_eq_right (by decide)]
  execute_pc L.lastField_20 .. L.lastField_24
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp [get_put,get_compared]

/-- At inputPass the first pass either rejects the row without any
writes or admits a second pass starting at the same two pointers. -/
theorem pass (fixLine : Correction) : Pass := by
  intro s req ys gas m h lo
  obtain ⟨stop,xs,act,place,targets⟩ := h.context
  have fuel := enough targets h.answer
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨a,step,fr,pair⟩ := beginPass targets h.answer j
  have names := initialNames targets
  obtain ⟨g,b,left,run,fb⟩ := validateRow pair targets.reach names ((fr.reg _ (by decide)).trans h.mode)
    (by omega : 1800000+allowance xs ys ≤ j)
  have f : Frame m b pairRegs := (fr.weaken (by decide)).trans fb
  rw [step,run,exitPC,finish]
  cases eq : Spec.fields req.names ys with
  | none => exact redo fixLine (h.held.keep f) (by omega)
  | some pairs =>
    simp only [Option.isSome_some,ite_true]
    obtain ⟨k,rfl⟩ := splitGas g 5
    obtain ⟨c,switch,fc,second⟩ := beginWrite ((f.reg _ (by decide)).trans h.mode) k
    obtain ⟨l,rfl⟩ := splitGas k 8
    obtain ⟨t,start,ft,next⟩ := beginPass ((targets.keep f).keep fc) ((h.answer.keep f).keep fc) l
    have all : Frame m t (.X6 :: pairRegs) :=
      ((f.weaken (by decide)).trans (fc.weaken (by decide))).trans (ft.weaken (by decide))
    rw [switch,start]
    exact commitRow next targets.reach names ((ft.reg _ (by decide)).trans second)
      (act.keep all) (place.keep (all.reg _ (by decide)) rfl) eq (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Input
