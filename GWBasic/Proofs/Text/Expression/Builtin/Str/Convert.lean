import GWBasic.Proofs.Text.Expression.Builtin.Str.Integer
import GWBasic.Proofs.Text.Expression.Builtin.Unary
import GWBasic.Proofs.Interactive.Conversion.Convert
import GWBasic.Proofs.Text.Expression.Scanned
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Interactive.Format.Render

/-! Integer arguments to STR$ are promoted exactly before entering the common decimal formatter. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}


open Interactive.Entry.Scan.Extended.Conversion (intBound intZero fromSmall)
open Interactive.Entry.Scan.Extended renaming exec → scanRun
open Interactive.Entry.Conversion (single_pack)

verify_text L.numberString .. L.stringDigits_20
verify_text L.stringDigits_28 .. L.stringDigits_36
verify_text L.positiveText_4 .. L.positiveText_8
verify_text L.copyDigitsText_8 .. L.copyDigitsText_24

abbrev changes : List XReg := .X30 :: .X8 :: Entry.Conversion.regs

def float (z : Int16) := Spec.MBF.pack .single (Value.integer z).negative (fromNat .single z.toInt.natAbs)

theorem sign (z : Int16) : (float z).negative = (Value.integer z).negative := by
  obtain ⟨ok,align,zero⟩ := fromSmall .single (intBound z)
  rcases ok with eq | ⟨norm,pos,hi⟩
  · have off := intZero z (zero (by rw [eq]))
    unfold float
    rw [eq,off];rfl
  · exact (single_pack norm pos hi align _).1

def Prepared (s : CPU.State) (v : Value) :=
  ∃ x : Value, Holds s x ∧ x.kind ≠ .integer ∧ x.negative = v.negative ∧ x.magnitudeText = v.magnitudeText

theorem convert (h : At n textpc%L.convert s m) (val : Holds s (.integer z))
    (code : s.get .X8 = 4) (link : CPU.returnPC s .X30 = textpc%L.stringDigits) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.stringDigits t u ∧
      Prepared t (.integer z) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+351) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,r,le,first,fr⟩ := Entry.Scan.Extended.Conversion.select (v:=.integer z)
    (kind:=.single) val.width_eq code (gas+345)
  obtain ⟨j,rfl⟩ := splitGas a 345
  have num := val.frame fr
  obtain ⟨g,t,le',run,ft,held⟩ := Entry.Scan.Extended.Conversion.promote (p:=.single)
    ((fr.reg _ (by decide)).trans code) num.2.2 num.1 (intBound z) (intZero z) j
  have ret : CPU.returnPC r .X30 = textpc%L.stringDigits := by
    rw [CPU.returnPC, fr.reg _ (by decide)];exact link
  rw [ret] at run
  have path : scanRun (gas+351) textpc%L.convert s = scanRun g textpc%L.stringDigits t :=
    first.trans run
  obtain ⟨u,after,kept,eq⟩ := scanned h path
  exact ⟨g,t,u,by omega,(fr.weaken (by decide)).trans (ft.weaken (by decide)),after,
    ⟨float z,held,(by change Spec.NumericType.single ≠ .integer;decide),sign z,promote (intBound z)⟩,kept,eq⟩

end GWBasic.Proofs.Text.Expression.Builtin.Str
