import GWBasic.Proofs.Text.Expression.Symbols.Heap.Letters

/-! A mismatching byte advances to the next binding. A full match stops at the rank check. -/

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


theorem matchBytes {ds : List UInt8}
    (h : At n textpc%L.compareLetter s m)
    (base : s.get .X5 = .ofNat 64 ptr) (dest : s.get .X14 = .ofNat 64 p)
    (pos : s.get .X16 = .ofNat 64 i) (len : s.get .X8 = .ofNat 64 (i+bs.length))
    (small : i+bs.length ≤ 40) (lhs : ptr+i+bs.length ≤ 65536) (rhs : p+i+bs.length ≤ 65536)
    (left : bytesAt s (ptr+i) bs) (right : bytesAt s (p+i) ds)
    (eq : bs.length = ds.length) (nonempty : 0 < bs.length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (if bs=ds then hit else miss) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7*bs.length) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction bs generalizing i ds s m with
  | nil => simp at nonempty
  | cons a bs ih =>
    cases ds with
    | nil => simp at eq
    | cons b ds =>
      simp only [List.length_cons,Nat.succ.injEq] at eq lhs rhs small len ⊢
      obtain ⟨l,ls⟩ := bytesAt.cons.mp left
      obtain ⟨r,rs⟩ := bytesAt.cons.mp right
      obtain ⟨v,j,fj,hj,kj,ej⟩ := letterPair h base dest pos (by omega) (by omega) l r (gas+7*bs.length+3)
      rw [show gas+7*(bs.length+1) = gas+7*bs.length+3+4 by omega,ej]
      by_cases same : a=b
      · cases same
        rw [ite_eq_left rfl] at hj
        have lens : v.get .X8 = .ofNat 64 (i+1+bs.length) := by
          rw [fj.reg _ (by decide),len];rw [show i+(bs.length+1) = i+1+bs.length by omega]
        obtain ⟨z,k,fk,hk,kk,pz,ek⟩ := increment hj ((fj.reg _ (by decide)).trans pos) lens (by omega)
          (gas+7*bs.length)
        have fr : Frame s z changes := (fj.weaken (by decide)).trans (fk.weaken (by decide))
        rw [ek]
        simp only [List.cons.injEq,true_and]
        by_cases last : bs.length = 0
        · rw [ite_eq_left last] at hk
          have ds0 := List.eq_nil_of_length_eq_zero (eq.symm.trans last)
          have bs0 := List.eq_nil_of_length_eq_zero last
          rw [ite_eq_left (bs0.trans ds0.symm)]
          exact ⟨_,z,k,by omega,fr,hk,kj.trans kk,rfl⟩
        rw [ite_eq_right last] at hk
        rw [Nat.add_assoc] at ls rs
        obtain ⟨g,t,u,le,ft,top,kt,et⟩ := ih hk ((fr.reg _ (by decide)).trans base)
          ((fk.reg _ (by decide)).trans ((fj.reg _ (by decide)).trans dest)) pz ((fk.reg _ (by decide)).trans lens)
          (by omega) (by omega) (by omega) (ls.same fr.mem) (rs.same fr.mem) eq (by omega)
        exact ⟨g,t,u,le,fr.trans ft,top,kj.trans (kk.trans kt),et⟩
      rw [ite_eq_right same] at hj
      rw [ite_eq_right (by simp [same])]
      exact ⟨_,v,j,by omega,fj.weaken (by decide),hj,kj,rfl⟩

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
