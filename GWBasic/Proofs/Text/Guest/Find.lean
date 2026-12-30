import GWBasic.Proofs.Text.Guest.Address

/-! Prove the full findByte call, including the saved segment, table scan and RET through X30. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

theorem prepare (h : At n textpc%L.haveSegment_12 s m) (cnt : HasWord m.data 66032 xs.length)
    (addr : s.get .X2 = BitVec.ofNat 64 a) (gas : Nat) :
    ∃ t u, Frame s t changes ∧ At n textpc%L.guestSearch t u ∧ Position t 0 a xs ∧
      t.get .X3 = BitVec.ofNat 64 xs.length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let q := s.put .X3 (.ofNat 64 xs.length)
  let v := q.put .X16 (ptr 0)
  let t := v.put .X5 (v.get .X3)
  obtain ⟨b,hb,kb,xb⟩ := h.assign (loadCount h.area.base cnt) (gas+2)
  obtain ⟨d,hd,kd,xd⟩ := hb.assign (start hb.area.base) (gas+1)
  obtain ⟨u,last',ku,eq⟩ := hd.step (textstep%L.haveSegment_20 v) gas
  have fr : Frame s t changes := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  refine ⟨t,u,fr,last',⟨?_,?_,?_⟩,?_,(kb.trans kd).trans ku,xb.trans (xd.trans eq)⟩ <;>
    simp [q,v,t,get_put,addr]

structure Lookup (env : Runtime) (off : Nat) (s : CPU.State) (d : MachineData) : Prop where
  address : s.get .X2 = .ofNat 64 (env.address off)
  count : s.get .X3 = .ofNat 64 env.bytes.length
  value : Found s d env.bytes.length (env.address off) (env.bytes.lookup (env.address off))

theorem find (h : At n textpc%L.findByte s m) (vars : Variables env s m.data)
    (mem : Guest env.bytes m.data) (off : s.get .X2 = .ofNat 64 a) (bound : a < 65536)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (CPU.returnPC s .X30) t u ∧
      CPU.PreservesUpper m.data u.data ∧ Lookup env a t u.data ∧
      Console.cycle .terminal (gas+3595) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨l,y,b,le,fy,hb,kb,addr,xb⟩ := compute h vars off bound (gas+3589)
  obtain ⟨j,rfl⟩ := splitGas l 3
  obtain ⟨ys,perm,table⟩ := cells mem
  have sz := mem.length
  rw [perm.length_eq] at sz
  have cnt : HasWord b.data 66032 ys.length := by
    rw [←perm.length_eq];exact (kb.memory _ _ (by decide) (by decide)).trans mem.count
  obtain ⟨q,d,fq,hd,pos,num,kd,xd⟩ := prepare hb cnt addr j
  obtain ⟨k,rfl⟩ := splitGas j (7*ys.length+1)
  have size : 0+ys.length ≤ 512 := by omega
  have limit : env.address a < 1048576 := Nat.mod_lt _ (by decide)
  obtain ⟨g,t,e,le',ft,he,ke,hit,xe⟩ := loop hd (table.keep size (kb.trans kd)) pos size limit k
  obtain ⟨z,rfl⟩ := splitGas g 1
  obtain ⟨u,last',ku,eq⟩ := he.step (textstep%L.guestSlot t) z
  have fr := (fy.trans fq).trans (ft.weaken (by decide))
  rw [CPU.returnPC,fr.reg _ (by decide)] at last'
  rw [Nat.zero_add] at hit
  rw [←Nat.add_assoc] at xd
  refine ⟨z,t,u,by omega,fr,last',((kb.trans kd).trans ke).trans ku,⟨?_,?_,?_⟩,
    xb.trans (xd.trans (xe.trans eq))⟩
  · rw [ft.reg _ (by decide),pos.key]
  · rw [ft.reg _ (by decide),num,perm.length_eq]
  · rw [perm.length_eq,permutation mem.unique perm]
    exact hit.keep sz ku

end GWBasic.Proofs.Text.Guest
