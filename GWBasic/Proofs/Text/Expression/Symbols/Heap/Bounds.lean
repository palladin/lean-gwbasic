import GWBasic.Proofs.Text.Expression.Symbols.Heap.Dimensions

/-! Relate both unsigned branch tests to strict bounds on each axis. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}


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
