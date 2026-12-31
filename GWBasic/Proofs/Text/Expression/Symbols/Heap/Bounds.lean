import GWBasic.Proofs.Text.Expression.Symbols.Heap.Dimensions

/-! Relate both unsigned branch tests to strict bounds on each axis. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame compared compared_ge get_compared)
open Kraken.AArch64 (MachineData)

variable {s t : CPU.State} {e : MachineData} {a i j p : Nat} {b : UInt8} {k : Success}
  {ix : List Nat}

namespace Heap

open Spec (Binding)

variable {row : Binding} {older : List Binding} {dims : List Nat}

verify_text L.compareLetter_64 .. L.indexString_4

abbrev positionPC : Int64 := textpc%L.compareLetter_80
def valid (ix dims : List Nat) := sub ix 0 < extent dims 0 ∧ sub ix 1 < extent dims 1
instance : Decidable (valid ix dims) := inferInstanceAs (Decidable (_ ∧ _))

theorem check (lhs : s.get .X16 = .ofNat 64 i) (rhs : s.get .X20 = .ofNat 64 j)
    (li : i ≤ 32767) (lj : j ≤ 32768) :
    (compared s .X16 (s.get .X20 <<< (0:Nat))).ge = true ↔ ¬i < j := by
  rw [compared_ge,lhs,rhs,BitVec.shiftLeft_zero,decide_eq_true_eq,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem bounds (axes : Axes ix row.dimensions s) (lim : Indices ix) (rec : Record s row older) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.compareLetter_64 s
      (if valid ix row.dimensions then positionPC else invalid) t := by
  let t := compared s .X16 (s.get .X20 <<< (0:Nat))
  have p := steps% L.compareLetter_64 .. L.compareLetter_68 from s
  have cmp := check axes.first axes.width (sub_bound lim 0) (extent_bound rec 0)
  by_cases a : sub ix 0 < extent row.dimensions 0
  case neg =>
    rw [ite_eq_left (cmp.mpr a)] at p
    rw [ite_eq_right (fun k => a k.1)]
    exact ⟨_,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (fun e => cmp.mp e a)] at p
  have q := extendStep (extendStep p (textstep%L.compareLetter_72 _)) (textstep%L.compareLetter_76 _)
  have both : (compared t .X17 (t.get .X21 <<< (0:Nat))).ge = true ↔ ¬sub ix 1 < extent row.dimensions 1 := by
    have := sub_bound lim 1
    have := extent_bound rec 1
    rw [compared_ge,get_compared,get_compared,axes.second,axes.height,BitVec.shiftLeft_zero,
      decide_eq_true_eq,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  by_cases b : sub ix 1 < extent row.dimensions 1
  · rw [ite_eq_right (fun e => both.mp e b)] at q
    rw [ite_eq_left (show valid _ _ from ⟨a,b⟩)]
    exact ⟨_,Frame.refl.cmp.cmp,q⟩
  rw [ite_eq_left (both.mpr b)] at q
  rw [ite_eq_right (fun k => b k.2)]
  exact ⟨_,Frame.refl.cmp.cmp,q⟩

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
