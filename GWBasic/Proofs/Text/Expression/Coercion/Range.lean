import GWBasic.Proofs.Text.Expression.Coercion.Integer
import GWBasic.Proofs.Text.Expression.Path

/-! Check the rounded integer sign and magnitude against the byte range. -/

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


open Interactive.Entry (compared compared_ge)
open Interactive.Entry.Packed (signWord)

verify_text L.asByte_12 .. L.asByte_20

theorem sign (val : Holds s (.integer z)) : (s.get .X23 != 0) = true ↔ z.toInt < 0 := by
  rw [val.1]
  by_cases neg : z < 0 <;> simp [signWord,Value.negative,neg] <;> simpa [Int16.lt_iff_toInt_lt] using neg

theorem range (val : Holds s (.integer z)) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.asByte_12 s
      (if 0 ≤ z.toInt ∧ z.toInt < 256 then textpc%L.asByte_24 else textpc%L.illegal) t := by
  have p := Path.step (textstep%L.asByte_12 s)
  by_cases neg : z.toInt < 0
  · rw [ite_eq_left ((sign val).mpr neg)] at p
    rw [ite_eq_right (by omega)]
    exact ⟨s,.refl,p.extend (by decide)⟩
  rw [ite_eq_right (mt (sign val).mp neg)] at p
  let t := compared s .X17 256
  have q := (p.add (Path.step (textstep%L.asByte_16 s))).add (Path.step (textstep%L.asByte_20 t))
  have ge : t.ge = true ↔ 256 ≤ z.toInt := by
    rw [show t = compared s .X17 256 from rfl,compared_ge,decide_eq_true_eq,BitVec.le_def,val.2.2]
    change 256 ≤ z.toInt.natAbs ↔ 256 ≤ z.toInt
    omega
  by_cases big : 256 ≤ z.toInt
  · rw [ite_eq_left (ge.mpr big)] at q
    rw [ite_eq_right (by omega)]
    exact ⟨t,Frame.refl.cmp,q⟩
  rw [ite_eq_right (mt ge.mp big)] at q
  rw [ite_eq_left (by omega)]
  exact ⟨t,Frame.refl.cmp,q⟩

theorem valid (val : Holds s (.integer z)) (pos : 0 ≤ z.toInt) :
    s.get .X17 = BitVec.ofNat 64 z.toInt.toNat := by
  have eq : z.toInt.natAbs = z.toInt.toNat := by omega
  rw [←eq,←val.2.2,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Coercion

end GWBasic.Proofs.Text.Expression
