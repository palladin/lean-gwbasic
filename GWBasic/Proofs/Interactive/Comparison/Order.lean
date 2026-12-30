import GWBasic.Proofs.Interactive.Comparison.Select
import GWBasic.Proofs.Interactive.Addition.Promote

namespace GWBasic.Proofs.Interactive.Entry

local macro "triple " next:ident cmp:term:max less:term:max moreOp:term:max : tactic => `(tactic| (
  intro gas s
  rw [$next ($cmp _),$next ($less _),BitVec.shiftLeft_zero]
  simp only [compared_ge,Bool.not_eq_true',decide_eq_false_iff_not]
  split
  · exact ⟨gas+1,_,by omega,Frame.refl.cmp,rfl⟩
  rw [$next ($moreOp _)]
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not]
  exact ⟨gas,_,Nat.le_refl _,Frame.refl.cmp,rfl⟩))

both_images_in Scan.Extended
namespace Arithmetic.Comparison

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Relation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x y : Magnitude}
  {rel : Relation}

/-- A CMP followed by unsigned less-than and not-equal branches. -/
private def Triple (pc lt gt eq : Int64) (a b : XReg) : Prop :=
  ∀ gas s, ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+3) pc s =
    exec g (if ¬ s.get b ≤ s.get a then lt else if s.get a = s.get b then eq else gt) t

private theorem signs :
    Triple pc%L.compareValues pc%L.greaterValue pc%L.lesserValue pc%L.compareValues_12 .X3 .X23 := by
  triple more step%L.compareValues step%L.compareValues_4 step%L.compareValues_8

private theorem exponents :
    Triple pc%L.compareValues_12 pc%L.smallerMagnitude pc%L.largerMagnitude pc%L.compareValues_24
      .X7 .X14 := by
  triple more step%L.compareValues_12 step%L.compareValues_16 step%L.compareValues_20

private theorem mantissas :
    Triple pc%L.compareValues_24 pc%L.smallerMagnitude pc%L.largerMagnitude pc%L.compareValues_36
      .X16 .X17 := by
  triple more step%L.compareValues_24 step%L.compareValues_28 step%L.compareValues_32

private def magPC : Ordering → Int64
  | .lt => pc%L.smallerMagnitude
  | .eq => pc%L.compareValues_36
  | .gt => pc%L.largerMagnitude

private theorem route (a b : Word) (eq : Int64) :
    (if ¬ b ≤ a then (pc%L.smallerMagnitude : Int64) else
      if a = b then eq else pc%L.largerMagnitude) =
     match compare a.toNat b.toNat with
     | .lt => pc%L.smallerMagnitude
     | .eq => eq
     | .gt => pc%L.largerMagnitude := by
  simp only [BitVec.le_def,← BitVec.toNat_inj]
  cases h : compare a.toNat b.toNat with
  | lt => rw [Nat.compare_eq_lt] at h; rw [ite_eq_left (by omega)]
  | eq => rw [Nat.compare_eq_eq] at h; rw [ite_eq_right (by omega),ite_eq_left h]
  | gt => rw [Nat.compare_eq_gt] at h; rw [ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem compareNat (a b : Int) (lo : 0 ≤ a) (lo' : 0 ≤ b) :
    compare a.toNat b.toNat = compare a b := by
  cases h : compare a b with
  | lt => rw [Int.compare_eq_lt] at h; exact Nat.compare_eq_lt.mpr (by omega)
  | eq => rw [Int.compare_eq_eq] at h; exact Nat.compare_eq_eq.mpr (by omega)
  | gt => rw [Int.compare_eq_gt] at h; exact Nat.compare_eq_gt.mpr (by omega)

structure Right (s : CPU.State) (x : Magnitude) : Prop where
  exponent : s.get .X14 = .ofInt 64 x.e
  mantissa : (s.get .X17).toNat = x.m

theorem Right.frame (h : Right s x) (fr : Frame s t []) : Right t x :=
  ⟨(fr.reg _ (by decide)).trans h.exponent,by rw [fr.reg _ (by decide),h.mantissa]⟩

def Bounded (x : Magnitude) : Prop := 0 ≤ x.e ∧ x.e ≤ 255

theorem bounded (ok : Storable p x) : Bounded x := ⟨(limits ok).1,(limits ok).2.1⟩

private theorem magnitudes (lhs : Second s x neg) (rhs : Right s y)
    (a : Bounded x) (b : Bounded y) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+6) pc%L.compareValues_12 s =
      exec g (magPC ((compare x.e y.e).then (compare x.m y.m))) t := by
  obtain ⟨ax,hx⟩ := a
  obtain ⟨ay,hy⟩ := b
  obtain ⟨k,u,left,fr,run⟩ := exponents (gas+3) s
  rw [route,lhs.expo,rhs.exponent,expNat ax (by omega),expNat ay (by omega),compareNat _ _ ax ay] at run
  rw [run]
  cases h : compare x.e y.e with
  | lt | gt => exact ⟨k,u,by omega,fr,rfl⟩
  | eq =>
    obtain ⟨i,rfl⟩ := splitGas k 3
    obtain ⟨g,t,lo,ft,go⟩ := mantissas i u
    rw [route,fr.reg _ (by decide),fr.reg _ (by decide),lhs.man,rhs.mantissa] at go
    refine ⟨g,t,by omega,fr.trans ft,?_⟩
    cases cmp : compare x.m y.m <;> rw [cmp] at go <;> exact go

private theorem direction (sg : s.get .X3 = signWord neg) (o : Ordering) (gas : Nat) :
    ∃ t, Frame s t [] ∧ exec (gas+2) (magPC o) s =
      exec (if o = .eq then gas+2 else gas) (relationPC (if neg then o.swap else o)) t := by
  cases o with
  | eq => cases neg <;> exact ⟨s,Frame.refl,rfl⟩
  | lt =>
    rw [magPC]
    scan_pc L.smallerMagnitude .. L.smallerMagnitude_4
    rw [compared_eq,sg]
    cases neg <;> exact ⟨_,Frame.refl.cmp,rfl⟩
  | gt =>
    rw [magPC]
    scan_pc L.largerMagnitude .. L.largerMagnitude_4
    rw [compared_eq,sg]
    cases neg <;> exact ⟨_,Frame.refl.cmp,rfl⟩

variable {other : Bool}

private theorem orderRun (lhs : Second s x neg) (rhs : Right s y)
    (sg : s.get .X23 = signWord other) (a : Bounded x) (b : Bounded y) (gas : Nat) :
    let ord := (compare x.e y.e).then (compare x.m y.m)
    let o := if neg != other then (if neg then Ordering.lt else .gt)
             else if neg then ord.swap else ord
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+11) pc%L.compareValues s = exec g (relationPC o) t := by
  dsimp only
  obtain ⟨k,u,left,fr,run⟩ := signs (gas+8) s
  rw [run,sg,lhs.sign]
  by_cases same : neg = other
  case neg =>
    refine ⟨k,u,by omega,fr,?_⟩
    cases neg <;> cases other <;> first | contradiction | rfl
  subst other
  have cmp : ¬¬signWord neg ≤ signWord neg := by cases neg <;> decide
  rw [ite_eq_right cmp,ite_eq_left rfl,ite_eq_right (by simp)]
  obtain ⟨i,rfl⟩ := splitGas k 6
  have lhs' : Second u x neg :=
    ⟨(fr.reg _ (by decide)).trans lhs.sign,(fr.reg _ (by decide)).trans lhs.expo,
      by rw [fr.reg _ (by decide),lhs.man]⟩
  obtain ⟨j,t,lo,ft,go⟩ := magnitudes lhs' (rhs.frame fr) a b i
  obtain ⟨z,rfl⟩ := splitGas j 2
  obtain ⟨v,fv,step⟩ := direction ((ft.reg _ (by decide)).trans lhs'.sign)
    ((compare x.e y.e).then (compare x.m y.m)) z
  refine ⟨_,v,?_,fr.trans (ft.trans fv),go.trans step⟩
  split <;> omega

theorem compareRaw (lhs : Second s x neg) (rhs : Right s y)
    (sg : s.get .X23 = signWord other) (a : Bounded x) (b : Bounded y)
    (tag : s.get .X5 = Flow.Expression.opWord (.test rel)) (lo : n+24 ≤ gas) :
    let ord := (compare x.e y.e).then (compare x.m y.m)
    let o := if neg != other then (if neg then Ordering.lt else .gt)
             else if neg then ord.swap else ord
    Decision s (exec gas pc%L.compareValues s) n (rel.holds o) := by
  obtain ⟨i,rfl⟩ := splitGas gas 11
  obtain ⟨g,t,left,fr,run⟩ := orderRun lhs rhs sg a b i
  rw [run]
  exact (decideRelation _ ((fr.reg _ (by decide)).trans tag) (by omega : n+13 ≤ g)).before fr

theorem compareValues (lhs : Second s x neg) (rhs : Number p y s)
    (sg : s.get .X23 = signWord other) (a : Storable p x) (b : Storable p y)
    (tag : s.get .X5 = Flow.Expression.opWord (.test rel)) (lo : n+24 ≤ gas) :
    let ord := (compare x.e y.e).then (compare x.m y.m)
    let o := if neg != other then (if neg then Ordering.lt else .gt)
             else if neg then ord.swap else ord
    Outcome s (exec gas pc%L.compareValues s) n (boolean (rel.holds o)) :=
  (compareRaw lhs ⟨rhs.exponent,rhs.mantissa⟩ sg (bounded a) (bounded b) tag lo).outcome

end Arithmetic.Comparison
end_images

end GWBasic.Proofs.Interactive.Entry
