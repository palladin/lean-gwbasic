import GWBasic.Proofs.Text.Guest.Loop

/-! Normalize the default segment and prove 20-bit wraparound after adding the unsigned offset. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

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

end GWBasic.Proofs.Text.Guest
