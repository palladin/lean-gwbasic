import GWBasic.Proofs.Text.Guest.Load

/-! Linear search returns either the matching slot or the first free slot. X5 distinguishes them even for an entry containing zero. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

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

end GWBasic.Proofs.Text.Guest
