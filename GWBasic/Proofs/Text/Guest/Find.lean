import GWBasic.Proofs.Text.Guest.Load

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put compared compared_eq splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {gas n i j a k : Nat}
  {b : UInt8} {xs ys : Rows} {env : Runtime}

/-! Linear search returns either the matching slot or the first free slot. X5 distinguishes them even for an entry containing zero. -/

verify_text L.guestSearch .. L.guestSearch
verify_text L.guestSearch_8 .. L.guestSlot

abbrev regs : List XReg := [.X0,.X16,.X5]

structure Position (s : CPU.State) (i a : Nat) (xs : Rows) : Prop where
  key : s.get .X2 = BitVec.ofNat 64 a
  base : s.get .X16 = ptr i
  count : s.get .X5 = BitVec.ofNat 64 xs.length

inductive Found (s : CPU.State) (d : MachineData) (i a : Nat) : Option UInt8 → Prop
  | none (size : s.get .X5 = 0) (base : s.get .X16 = ptr i) : Found s d i a .none
  | some {b : UInt8} (j : Nat) (lt : j < i) (size : s.get .X5 ≠ 0) (base : s.get .X16 = ptr j)
      (cell : Cell d j a b) : Found s d i a (.some b)

theorem Found.keep {o : Option UInt8} (h : Found s d i a o) (hi : i ≤ 512)
    (fr : CPU.PreservesUpper d e) : Found s e i a o := by
  cases h with
  | none sz base => exact .none sz base
  | some j lt sz base cell => exact .some j lt sz base (cell.keep (by omega) fr)

theorem test (h : At n textpc%L.guestSearch s m) (table : Cells m.data i ((k,b)::xs))
    (pos : Position s i a ((k,b)::xs)) (size : i+xs.length+1 ≤ 512) (addr : a < 1048576) (gas : Nat) :
    ∃ t u, Frame s t [.X0] ∧ At n (if k = a then textpc%L.guestSlot else textpc%L.guestSearch_16) t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X5 ≠ 0 ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have nz : s.get .X5 ≠ 0 := by
    rw [pos.count,List.length_cons,Ne,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ ≠ 0
    omega
  obtain ⟨y,hy,ky,xy⟩ := h.step (textstep%L.guestSearch s) (gas+3)
  rw [ite_eq_right (mt beq_iff_eq.mp nz)] at hy
  have cell := table.head.keep (by omega) ky
  have loc : CPU.val y.data .X16 = ptr i := (hy.rep.state.data.vars .X16).trans pos.base
  obtain ⟨z,hz,kz,xz⟩ := hy.assign (key loc cell) (gas+2)
  let q := s.put .X0 (.ofNat 64 k)
  let t := compared q .X0 (q.get .X2 <<< 0)
  have f : Frame s t [.X0] := (Frame.refl.put (by decide)).cmp
  obtain ⟨d,hd,kd,xd⟩ := hz.step (textstep%L.guestSearch_8 q) (gas+1)
  obtain ⟨u,last',ku,eq⟩ := hd.step (textstep%L.guestSearch_12 t) gas
  have test : t.equal = true ↔ k = a := by
    have := cell.1
    unfold t q
    rw [compared_eq,BitVec.shiftLeft_zero,get_put,get_put,ite_eq_left rfl,
      ite_eq_right (by decide),pos.key,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  simp only [test] at last'
  exact ⟨t,u,f,last',((ky.trans kz).trans kd).trans ku,by rw [f.reg _ (by decide)];exact nz,
    xy.trans (xz.trans (xd.trans eq))⟩

theorem nextSlot (pos : Position s i a ((k,b)::xs)) :
    ∃ t, Frame s t regs ∧ Position t (i+1) a xs ∧ Path 3 textpc%L.guestSearch_16 s textpc%L.guestSearch t := by
  have path := steps% L.guestSearch_16 .. L.guestSearch_24 from s
  refine ⟨_,by keep_registers,⟨?_,?_,?_⟩,path⟩
  · simp [get_put,pos.key]
  · simp [get_put,pos.base,ptr]
    rw [show 139264 + 8*(i+1) = 139264+8*i+8 by omega]
    simp only [BitVec.ofNat_add]
  · simp [get_put,pos.count]
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-! At most seven instructions for each occupied slot. A miss reaches the next entry without reading an unoccupied key. -/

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

/-! Normalize the default segment and prove 20-bit wraparound after adding the unsigned offset. -/

verify_text L.findByte_4 .. L.haveSegment_8
verify_text L.haveSegment_20 .. L.haveSegment_20

theorem choose (val : s.get .X0 = .ofNat 64 (env.segment.elim 0 Nat.succ))
    (small : env.segment.getD 4096 < 65536) :
    ∃ t, Frame s t [.X0] ∧ t.get .X0 = .ofNat 64 (env.segment.getD 4096 + 1) ∧
      Path 2 textpc%L.findByte_4 s textpc%L.haveSegment t := by
  have br := Path.step (textstep%L.findByte_4 s)
  rw [val] at br
  cases eq : env.segment with
  | none =>
    rw [eq,ite_eq_right (by decide)] at br
    exact ⟨_,Frame.refl.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      extendStep br (textstep%L.findByte_8 _)⟩
  | some seg =>
    rw [eq] at br val small
    have nz : ((BitVec.ofNat 64 (seg+1)) != 0) = true := by
      change seg < 65536 at small
      rw [bne_iff_ne,Ne,←BitVec.toNat_inj,BitVec.toNat_ofNat]
      change _ ≠ 0;omega
    simp only [Option.elim,Nat.succ_eq_add_one,nz,ite_true] at br
    exact ⟨s,.refl,val,br.extend (by decide)⟩

abbrev changes : List XReg := [.X0,.X2,.X3,.X5,.X16]

theorem address (small : env.segment.getD 4096 < 65536) (bound : a < 65536)
    (seg : s.get .X0 = .ofNat 64 (env.segment.getD 4096 + 1)) (off : s.get .X2 = .ofNat 64 a) :
    ∃ t, Frame s t changes ∧ t.get .X2 = .ofNat 64 (env.address a) ∧
      Path 3 textpc%L.haveSegment s textpc%L.haveSegment_12 t := by
  have path := steps% L.haveSegment .. L.haveSegment_8 from s
  have sub : s.get .X0 - 1 = .ofNat 64 (env.segment.getD 4096) := by
    rw [seg,BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  refine ⟨_,by keep_registers,?_,path⟩
  simp only [get_put,ite_true,reduceCtorEq,ite_false,sub,off,←BitVec.toNat_inj,BitVec.toNat_and,
    BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 65536 < 2^64))]
  rw [show (1048575 : Word).toNat = 2^20-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Spec.Environment.address]
  omega

theorem compute (h : At n textpc%L.findByte s m) (vars : Variables env s m.data)
    (val : s.get .X2 = .ofNat 64 a) (bound : a < 65536) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.haveSegment_12 t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X2 = .ofNat 64 (env.address a) ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := s.put .X0 (.ofNat 64 (env.segment.elim 0 Nat.succ))
  have fq : Frame s q [.X0] := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,xb⟩ := h.assign (segment h.area.base vars.segment) (gas+5)
  obtain ⟨z,fz,seg,path⟩ := choose (s := q) (by simp [q,get_put]) vars.segmentBound
  have prev := fq.trans fz
  obtain ⟨t,ft,addr,sum⟩ := address vars.segmentBound bound seg ((prev.reg _ (by decide)).trans val)
  obtain ⟨g,u,le,last',ku,eq⟩ := hb.walk (path.add sum) gas
  exact ⟨g,t,u,le,(prev.weaken (by decide)).trans ft,last',kb.trans ku,addr,xb.trans eq⟩

/-! Prove the full findByte call, including the saved segment, table scan and RET through X30. -/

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
