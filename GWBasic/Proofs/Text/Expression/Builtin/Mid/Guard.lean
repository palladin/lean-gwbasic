import GWBasic.Proofs.Text.Expression.Builtin.Mid.Span

/-! Prove both bounds checks before reading a MID$ byte. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Mid

open Temps (ptr position plus)
open High (HasByte writeByte)
open Literal (Copied)
variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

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
