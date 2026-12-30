import GWBasic.Proofs.Text.Expression.Binary.Power.Shift

/-! The nonzero exponent path through the guard, variable shift and large-exponent branch. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}


theorem measure (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161)
    (mant : (s.get .X17).toNat = v.m) (expo : (s.get .X14).toNat = v.e.toNat)
    (c : s.get .X7 = 0) (b : s.get .X3 = 0) :
    ∃ t, Frame s t partRegs ∧ Parts t v ∧ Path 9 textpc%L.powerSplit_20 s textpc%L.powerSignCheck t := by
  have pos := (bounds ok nz).2.2.1
  have shift : ((160:Word) - s.get .X14).toNat = (160-v.e).toNat := by
    rw [BitVec.toNat_sub,expo,show (160:Word).toNat = 160 from rfl];omega
  have q := steps% L.powerSplit_20 .. L.powerSplit_32 from s
  simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,decide_eq_true_eq,
    BitVec.le_def,BitVec.shiftLeft_zero,shift,show (64:Word).toNat = 64 from rfl] at q
  by_cases big : 64 ≤ (160-v.e).toNat
  · rw [ite_eq_left big] at q
    obtain ⟨cnt,bits⟩ := tiny ok nz hi big
    refine ⟨_,?_,⟨?_,?_,?_⟩,q.extend (by decide)⟩
    · keep_registers
    all_goals simp [get_put,get_compared,c,b,cnt,bits,expo]
  rw [ite_eq_right big] at q
  let t := compared ((s.put .X20 160).put .X20 (160-s.get .X14)) .X20 64
  have f : Frame s t [.X20] := by unfold t;keep_registers
  obtain ⟨u,fr,h,r⟩ := shifted ok nz hi (s := t) (by rw [f.reg _ (by decide),mant])
    (by rw [f.reg _ (by decide),expo]) (by simp [t,get_put,get_compared];exact shift) (by omega)
  have path := q.add r
  exact ⟨_,(f.weaken (by decide)).trans fr,h,path⟩

theorem splitExponent (ok : Storable .single v) (nz : v.m ≠ 0)
    (num : Number .single v s) :
    ∃ t, Frame s t partRegs ∧ Parts t v ∧ Path 14 textpc%L.powerSplit s textpc%L.powerSignCheck t := by
  obtain ⟨_,_,lo,hi⟩ := bounds ok nz
  have expo : (s.get .X14).toNat = v.e.toNat := by rw [num.exponent,BitVec.toNat_ofInt];omega
  have nonzero : ¬ (s.get .X17 == 0) = true := by
    rw [beq_iff_eq,←BitVec.toNat_inj,num.mantissa];exact nz
  have first := Path.step (textstep%L.powerSplit s)
  rw [ite_eq_right nonzero] at first
  have q := extendStep (extendStep (extendStep (extendStep first (textstep%L.powerSplit_4 _)) (textstep%L.powerSplit_8 _)) (textstep%L.powerSplit_12 _)) (textstep%L.powerSplit_16 _)
  have check : ¬(161:Word) ≤ s.get .X14 ↔ v.e < 161 := by
    rw [BitVec.le_def,expo,show (161:Word).toNat = 161 from rfl];omega
  simp only [compared_ge,get_put,reduceCtorEq,ite_false,decide_eq_true_eq] at q
  by_cases big : (161:Word) ≤ s.get .X14
  · rw [ite_eq_left big] at q
    have r := extendStep q (textstep%L.largePower _)
    obtain ⟨cnt,bits,_⟩ := large ok nz (by have notSmall : ¬ v.e < 161 := fun h => check.mpr h big;omega)
    refine ⟨_,?_,⟨?_,?_,?_⟩,r.extend (by decide)⟩
    · keep_registers
    all_goals simp [get_put,get_compared,cnt,bits,expo]
  rw [ite_eq_right big] at q
  let t := compared ((s.put .X7 0).put .X3 0) .X14 161
  have f : Frame s t [.X7,.X3] := by unfold t;keep_registers
  obtain ⟨u,fr,h,r⟩ := measure ok nz (check.mp big) (s := t)
    (by rw [f.reg _ (by decide),num.mantissa]) (by rw [f.reg _ (by decide),expo])
    (by simp [t,get_put,get_compared]) (by simp [t,get_put,get_compared])
  have path := q.add r
  exact ⟨_,(f.weaken (by decide)).trans fr,h,path⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
