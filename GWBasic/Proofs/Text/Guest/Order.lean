import GWBasic.Proofs.Text.Guest.Cells

/-! A guest write replaces an existing slot or appends a previously unseen address. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

def erase (a : Nat) (xs : Rows) := xs.filter (fun x => x.1 != a)

def put (a : Nat) (b : UInt8) (xs : Rows) := (a,b) :: erase a xs

theorem uniquePut (h : Guest xs d) : ((put a b xs).map Prod.fst).Nodup := by
  rw [put,List.map_cons,List.nodup_cons]
  refine ⟨?_,h.unique.sublist (List.Sublist.map _ List.filter_sublist)⟩
  intro mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  exact (bne_iff_ne.mp (List.mem_filter.mp hp).2) eq

theorem absent (miss : xs.lookup a = none) : erase a xs = xs :=
  List.filter_eq_self.mpr fun p mem =>
    bne_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp miss p mem)))

theorem perm (p : xs.Perm ys) : (put a b xs).Perm (put a b ys) :=
  .cons _ (p.filter _)

theorem replace (h : (xs.map Prod.fst).Nodup) (lt : i < xs.length)
    (key : xs[i].1 = a) : (put a b xs).Perm (xs.set i (a,b)) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons p xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    cases i with
    | zero =>
      have eq : p.1 = a := key
      have all : erase a xs = xs := by
        apply List.filter_eq_self.mpr
        intro q mem
        exact bne_iff_ne.mpr fun e => h.1 (List.mem_map.mpr ⟨q,mem,e.trans eq.symm⟩)
      rw [put,erase,List.filter_cons,ite_eq_right (by simp [eq]),show xs.filter (fun x => x.1 != a) = xs from all]
      exact List.Perm.refl _
    | succ i =>
      have lt' : i < xs.length := by simpa using lt
      have key' : xs[i].1 = a := key
      have ne : p.1 ≠ a := fun e => h.1 (List.mem_map.mpr ⟨_,List.getElem_mem lt',key'.trans e.symm⟩)
      have step := ih h.2 lt' key'
      rw [put,erase,List.filter_cons,ite_eq_left (bne_iff_ne.mpr ne),List.set_cons_succ]
      exact (List.Perm.swap _ _ _).trans (.cons p step)

theorem Cell.keyEq {c : UInt8} (h : Cell d i a b) (other : Cell d i k c) : a = k := by
  have eq := Option.some.inj (h.2.1.symm.trans other.2.1)
  have decode (v : BitVec 32) : BitVec.ofBytes 32 (v.toBytes 4) = v := BitVec.ofInt_ofBytes_toBytes 32 4 rfl v
  have val := congrArg (BitVec.ofBytes 32) eq
  rw [decode,decode,←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at val
  have := h.1
  have := other.1
  omega

end GWBasic.Proofs.Text.Guest
