import GWBasic.Proofs.Text.Expression.Builtin.Floor.Shift

/-! The sign check distinguishes truncation, exact negative values and negative fractions. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Normal Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j k n bits : Nat}

open Core AArch64 Interactive
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}

theorem shifted (h : Data p x neg) (r : Registers p x neg s) (lo : 129 ≤ x.e) (hi : x.e < scale p)
    (value : (s.get .X20).toNat = scale p) :
    Route p x neg 7 textpc%L.floorShift_16 s := by
  obtain ⟨q,fq,bits,quot,path⟩ := move h r lo hi value
  have regsQ := r.keep fq
  have br := extendStep path (textstep%L.floorShift_24 q)
  cases neg with
  | false =>
    rw [regsQ.sign,ite_eq_left (by decide)] at br
    exact ⟨_,q,fq,.pack regsQ hi (by simp [whole,quot]),br.extend (by decide)⟩
  | true =>
    rw [regsQ.sign,ite_eq_right (by decide)] at br
    obtain ⟨t,ft,cond⟩ := compare h regsQ lo hi bits quot
    have rr := regsQ.keep ft
    have all := fq.trans (ft.weaken (by decide))
    by_cases exactInt : x.m % 2^shift p x = 0
    · rw [ite_eq_left exactInt] at cond
      have same : rounded p x true = x := by
        rw [below h hi]
        simp only [whole,exactInt,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero]
        exact reassemble h lo hi exactInt
      exact ⟨_,t,all,.direct (by rw [same];exact rr),(br.add cond).extend (by decide)⟩
    rw [ite_eq_right exactInt] at cond
    have run := extendStep (br.add cond) (textstep%L.floorShift_40 t)
    have wholeEq : whole p x true = x.m / 2^shift p x + 1 := by simp [whole,exactInt]
    have bound := h.bound hi
    have copy : (t.get .X19).toNat = x.m / 2^shift p x := by
      rw [ft.reg _ (by decide),quot]
    refine ⟨_,_,all.put (by decide),.pack (rr.keep (Frame.refl.put (rs := regs) (by decide))) hi ?_,run⟩
    rw [get_put,ite_eq_left rfl,BitVec.toNat_add,copy,show (1 : Word).toNat = 1 from rfl,←wholeEq,Nat.mod_eq_of_lt bound]

theorem route (h : Data p x neg) (r : Registers p x neg s) (value : (s.get .X20).toNat = scale p) :
    Route p x neg 11 textpc%L.floorShift s := by
  have expo := upto h r
  let q := compared s .X14 (s.get .X20 <<< 0)
  have fq : Frame s q regs := Frame.refl.cmp
  have top : q.ge = true ↔ (scale p : Int) ≤ x.e := by
    have := h.exponent
    unfold q
    rw [compared_ge,decide_eq_true_eq,BitVec.le_def,BitVec.shiftLeft_zero,value,expo]
    omega
  have br := steps% L.floorShift .. L.floorShift_4 from s
  by_cases large : (scale p : Int) ≤ x.e
  · rw [ite_eq_left (top.mpr large)] at br
    have same : rounded p x neg = x := by
      rw [rounded,ite_eq_left (by unfold scale at large;omega)]
    exact ⟨_,q,fq,.direct (by rw [same];exact r.keep fq),br.extend (by decide)⟩
  rw [ite_eq_right (mt top.mp large)] at br
  let t := compared q .X14 129
  have ft : Frame s t [] := Frame.refl.cmp.cmp
  have low : (!t.ge) = true ↔ x.e < 129 := by
    unfold t
    rw [compared_ge,fq.reg _ (by decide),Bool.not_eq_true',decide_eq_false_iff_not,
      BitVec.le_def,expo]
    change ¬129 ≤ x.e.toNat ↔ _
    omega
  have run := br.add (steps% L.floorShift_8 .. L.floorShift_12 from q)
  by_cases small : x.e < 129
  · rw [ite_eq_left (low.mpr small)] at run
    exact ⟨_,t,ft.weaken (by decide),.small (r.keep ft) small,run.extend (by decide)⟩
  rw [ite_eq_right (mt low.mp small)] at run
  obtain ⟨dst,u,fu,done,path⟩ := shifted h (r.keep ft) (by omega) (by omega)
    (by rw [ft.reg _ (by decide),value])
  exact ⟨dst,u,(ft.weaken (by decide)).trans fu,done,run.add path⟩

end GWBasic.Proofs.Text.Expression.Builtin.Floor
