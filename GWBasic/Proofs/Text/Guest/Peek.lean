import GWBasic.Proofs.Text.Guest.Find
import GWBasic.Proofs.Text.Expression.Bytes

/-! The default BIOS byte at 0410h applies only to unassigned locations. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

verify_text L.peekByte .. L.peekByte_12
verify_text L.peekByte_20 .. L.defaultByte_16

theorem read (valid : Mem.loadBytes d.dmem (CPU.val d .X16 + 4) 1 = some [b]) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.peekByte_16⟩ (opcode textpc%L.peekByte_16) =
      .ok ⟨CPU.assign d .X17 (CPU.widen b),textpc%L.peekByte_20⟩ := by
  change Kraken.Effects.run 0 (d.load (BitVec.ofInt 64 (((CPU.val d .X16).take 64).signed + (4 : Int64).toInt)) .W8
    (fun x u => .done ⟨CPU.assign u .X17 ((x.zeroExtend 32).zeroExtend 64),textpc%L.peekByte_20⟩)) = _
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed,
    BitVec.ofInt_add,BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [valid]
  dsimp only
  have extend (v : UInt8) :
      ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = CPU.widen v := by
    revert v;decide +kernel
  split <;> rw [extend] <;> rfl

theorem defaultByte (value : s.get .X2 = BitVec.ofNat 64 a) (limit : a < 1048576) :
    ∃ t, Frame s t [.X17] ∧ t.get .X17 = CPU.widen (if a == 1040 then 32 else 0) ∧
      Path 5 textpc%L.defaultByte s textpc%L.functionInteger t := by
  let q := compared (s.put .X17 0) .X2 1040
  have neq : (!q.equal) = true ↔ a ≠ 1040 := by
    unfold q
    rw [compared_eq,get_put,ite_eq_right (by decide),value,Bool.not_eq_true',beq_eq_false_iff_ne,Ne,
      ←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ ≠ 1040 ↔ _
    omega
  have path := steps% L.defaultByte .. L.defaultByte_8 from s
  have fr : Frame s q [.X17] := (Frame.refl.put (by decide)).cmp
  by_cases hit : a = 1040
  · rw [ite_eq_right (mt neq.mp (not_not_intro hit))] at path
    exact ⟨_,fr.put (by decide),by rw [hit,get_put,ite_eq_left rfl];rfl,
      path.add (steps% L.defaultByte_12 .. L.defaultByte_16 from q)⟩
  rw [ite_eq_left (neq.mpr hit)] at path
  exact ⟨q,fr,by rw [ite_eq_right (mt beq_iff_eq.mp hit)];unfold q;rw [get_compared,get_put,ite_eq_left rfl];rfl,
    path.extend (by decide)⟩

theorem get (h : At n textpc%L.peekByte_12 s m) (value : Lookup env a s m.data)
    (len : env.bytes.length ≤ 512) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X17] ∧ At n textpc%L.functionInteger t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X17 = CPU.widen (env.peek a) ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨y,hy,ky,xy⟩ := h.step (textstep%L.peekByte_12 s) (gas+5)
  have found := value.value.keep len ky
  simp only [Spec.Environment.peek]
  cases eq : env.bytes.lookup (env.address a) with
  | none =>
    rw [eq] at found
    cases found with
    | none zero _ =>
      rw [ite_eq_left (beq_iff_eq.mpr zero)] at hy
      obtain ⟨t,fr,val,path⟩ := defaultByte value.address (Nat.mod_lt _ (by decide))
      obtain ⟨g,u,le,last',ku,step⟩ := hy.walk path gas
      exact ⟨g,t,u,le,fr,last',ky.trans ku,val,xy.trans step⟩
  | some b =>
    rw [eq] at found
    cases found with
    | some j _ nz base cell =>
      rw [ite_eq_right (mt beq_iff_eq.mp nz)] at hy
      have ptr : CPU.val y.data .X16 = Guest.ptr j := (hy.rep.state.data.vars .X16).trans base
      obtain ⟨d,hd,kd,xd⟩ := hy.assign (read (b := b) (by rw [ptr];exact cell.2.2)) (gas+4)
      let t := s.put .X17 (CPU.widen b)
      obtain ⟨u,last',ku,step⟩ := hd.step (textstep%L.peekByte_20 t) (gas+3)
      exact ⟨_,t,u,by omega,Frame.refl.put (by decide),last',(ky.trans kd).trans ku,
        by simp [t,get_put],xy.trans (xd.trans step)⟩

end GWBasic.Proofs.Text.Guest
