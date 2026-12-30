import GWBasic.Proofs.Text.Expression.Coercion.Call
import GWBasic.Proofs.Text.Expression.Steps

/-! Form the unsigned sixteen-bit offset from magnitude and sign, including -32768. -/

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

namespace Coercion

open Calls (Link Slot Space)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (convert checkValue exitPC Stage Checked)
open Spec (Diagnostic Value)
variable {p q cap j : Nat} {next target : Int64} {x : Value} {z : Int16}


verify_text L.signedWord_8 .. L.signedWord_8
verify_text L.signedWord_20 .. L.positiveWord_4

theorem mask (y : Word) : (y &&& 65535).toNat = y.toNat % 65536 := by
  rw [BitVec.toNat_and]
  change y.toNat &&& (2^16-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem encoded (val : Holds s (.integer z)) :
    ∃ t, Frame s t regs ∧ t.get .X17 = BitVec.ofNat 64 z.toUInt16.toNat ∧
      Path 4 textpc%L.signedWord_20 s (CPU.returnPC s .X30) t := by
  have br := Path.step (textstep%L.signedWord_20 s)
  have size := Entry.Packed.int16 z
  have lt := z.toUInt16.toNat_lt
  have bound : z.toUInt16.toNat < 65536 := lt
  have test : (s.get .X23 == 0) = true ↔ 0 ≤ z.toInt := by
    simpa [beq_iff_eq,bne_iff_ne] using not_congr (sign val)
  by_cases pos : 0 ≤ z.toInt
  · rw [ite_eq_left (test.mpr pos)] at br
    have run := br.add (steps% L.positiveWord .. L.positiveWord_4 from s)
    simp only [CPU.returnPC,get_put,reduceCtorEq,ite_false] at run
    refine ⟨_,Frame.refl.put (by decide),?_,run.extend (by decide)⟩
    rw [get_put,ite_eq_left rfl,←BitVec.toNat_inj,mask,val.2.2,BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right (mt test.mp pos)] at br
  have run := br.add (steps% L.signedWord_24 .. L.positiveWord_4 from s)
  simp only [CPU.returnPC,get_put,reduceCtorEq,ite_false] at run
  refine ⟨_,(Frame.refl.put (by decide)).put (by decide),?_,run⟩
  rw [get_put,ite_eq_left rfl,ite_true,←BitVec.toNat_inj,mask,BitVec.toNat_ofNat]
  simp only [BitVec.shiftLeft_zero,BitVec.toNat_sub,show (0 : Word).toNat = 0 from rfl,val.2.2]
  omega

end Coercion

end GWBasic.Proofs.Text.Expression
