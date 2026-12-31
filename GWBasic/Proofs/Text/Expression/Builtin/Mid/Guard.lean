import GWBasic.Proofs.Text.Expression.Builtin.Mid.Span

/-! Prove both bounds checks before reading a MID$ byte. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame)
open Kraken.AArch64 (MachineData MachineState)
open Spec (Datum)
open Temps (At Kept)
open Control.Reference (keep)

variable {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat} {a n : Nat}
  {b : UInt8}

namespace Builtin

variable {done : Action.Done Datum} {x : String} {i : Word}

namespace Mid

variable {j count first : Nat}

verify_text L.substringByte .. L.substringByte_12

open Entry (compared compared_ge compared_eq)

def dest (x : String) (first count j : Nat) : Int64 :=
  if j < (chars x first count).length then textpc%L.substringByte_16 else textpc%L.substringEnd

theorem guard (h : At (n+1) textpc%L.substringByte s m) (span : Span n i x first count j s m.data)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [] ∧ At (n+1) (dest x first count j) t u ∧
      Span n i x first count j t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := compared s .X3 (s.get .X21 <<< 0)
  let t := compared q .X22 (q.get .X20 <<< 0)
  have short := span.src.short
  have := span.amount
  have := span.pos
  have := span.bound
  have le := span.done
  rw [length] at le
  have fq : Frame s q [] := Frame.refl.cmp
  have eq : q.equal = true ↔ j = count := by
    unfold q
    rw [compared_eq,BitVec.shiftLeft_zero,span.index,span.requested,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  obtain ⟨a,ha,ka,xa⟩ := h.step (textstep%L.substringByte s) (gas+3)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substringByte_4 q) (gas+2)
  by_cases stop : j = count
  · rw [ite_eq_left (eq.mpr stop)] at hb
    rw [dest,length,ite_eq_right (by omega)]
    exact ⟨_,q,b,by omega,fq,hb,span.keep fq (ka.trans kb),.upper (ka.trans kb),xa.trans xb⟩
  rw [ite_eq_right (mt eq.mp stop)] at hb
  have endTest : (!t.ge) = true ↔ x.length < first+j := by
    unfold t
    rw [compared_ge,BitVec.shiftLeft_zero,fq.reg _ (by decide),fq.reg _ (by decide),span.len,span.cursor,
      Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  obtain ⟨d,hd,kd,xd⟩ := hb.step (textstep%L.substringByte_8 q) (gas+1)
  obtain ⟨u,last',ku,eq'⟩ := hd.step (textstep%L.substringByte_12 t) gas
  have ft : Frame s t [] := fq.cmp
  have high := (ka.trans kb).trans (kd.trans ku)
  refine ⟨gas,t,u,Nat.le_refl _,ft,?_,span.keep ft high,.upper high,xa.trans (xb.trans (xd.trans eq'))⟩
  rw [dest,length]
  by_cases endPos : x.length < first+j
  · rw [ite_eq_left (endTest.mpr endPos)] at last'
    rw [ite_eq_right (by omega)]
    exact last'
  · rw [ite_eq_right (mt endTest.mp endPos)] at last'
    rw [ite_eq_left (by omega)]
    exact last'

end Mid
end Builtin
end GWBasic.Proofs.Text.Expression
