import GWBasic.Proofs.Text.Guest.Search

/-! At most seven instructions for each occupied slot. A miss reaches the next entry without reading an unoccupied key. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

theorem loop (h : At n textpc%L.guestSearch s m) (table : Cells m.data i xs)
    (pos : Position s i a xs) (size : i+xs.length ≤ 512) (addr : a < 1048576) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t regs ∧ At n textpc%L.guestSlot t u ∧
      CPU.PreservesUpper m.data u.data ∧ Found t u.data (i+xs.length) a (xs.lookup a) ∧
      Console.cycle .terminal (gas+7*xs.length+1) (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction xs generalizing s m i gas with
  | nil =>
    have zero : s.get .X5 = 0 := pos.count
    obtain ⟨u,last',ku,eq⟩ := h.step (textstep%L.guestSearch s) gas
    rw [ite_eq_left (beq_iff_eq.mpr zero)] at last'
    exact ⟨gas,s,u,Nat.le_refl _,.refl,last',ku,.none zero pos.base,eq⟩
  | cons p xs ih =>
    obtain ⟨k,b⟩ := p
    rw [List.length_cons] at size ⊢
    rw [show gas+7*(xs.length+1)+1 = gas+7*xs.length+4+4 by omega]
    obtain ⟨q,y,fr,hy,ky,nz,xy⟩ := test h table pos (by omega) addr (gas+7*xs.length+4)
    have tmp := table.keep size ky
    by_cases hit : k = a
    · subst k
      rw [ite_eq_left rfl] at hy
      rw [List.lookup_cons_self]
      exact ⟨_,q,y,by omega,fr.weaken (by decide),hy,ky,
        .some i (by omega) nz ((fr.reg _ (by decide)).trans pos.base) tmp.head,xy⟩
    rw [ite_eq_right hit] at hy
    have qpos : Position q i a ((k,b)::xs) :=
      ⟨(fr.reg _ (by decide)).trans pos.key,(fr.reg _ (by decide)).trans pos.base,
        (fr.reg _ (by decide)).trans pos.count⟩
    obtain ⟨d,fd,pd,path⟩ := nextSlot qpos
    obtain ⟨g,z,le,hz,kz,xz⟩ := hy.walk path (gas+7*xs.length+1)
    obtain ⟨j,rfl⟩ := splitGas g (7*xs.length+1)
    obtain ⟨l,t,u,le',ft,last',ku,found,eq⟩ :=
      ih hz (tmp.tail.keep (by omega) kz) pd (by omega) j
    rw [show i+(xs.length+1) = i+1+xs.length by omega, List.lookup,
      beq_eq_false_iff_ne.mpr (Ne.symm hit)]
    rw [←Nat.add_assoc] at xz
    exact ⟨l,t,u,by omega,((fr.weaken (by decide)).trans fd).trans ft,last',
      (ky.trans kz).trans ku,found,xy.trans (xz.trans eq)⟩

end GWBasic.Proofs.Text.Guest
