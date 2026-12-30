import GWBasic.Proofs.Text.Print.Using.Round
import GWBasic.Proofs.Text.Expression.Builtin.Str.Integer

/-! Factor the original fixed field into rounding, decimal point placement, sign and padding. Canonical decimal conversion also applies to an integer promoted to single precision. -/

namespace GWBasic.Proofs.Text.Print.Using

open Spec (Value)
open Spec.MBF (Precision magnitude precision zeros decimalDigits unpack)
variable {n k i j places width : Nat} {e : Int} {v : Value} {p : Precision}


def amount (v : Value) (places : Nat) : Nat :=
  let (n, exponent) := match v with
    | .integer i => (i.toInt.natAbs, (0 : Int))
    | _ =>
      let p := precision v.kind v.kind
      let (digits, power) := decimalDigits p (magnitude v)
      (digits, power + 1 - (p.digits : Int))
  units n (exponent + places)

def decimal (p : Precision) (x : Spec.MBF.Magnitude) (places : Nat) :=
  let (digits,power) := decimalDigits p x
  units digits (power+1-p.digits+places)

def digits (n places : Nat) :=
  let ds := (toString n).toList
  zeros (places+1-ds.length) ++ ds

def point (places : Nat) (ds : List Char) :=
  if places == 0 then ds else
    ds.take (ds.length-places) ++ ['.'] ++ ds.drop (ds.length-places)

def signed (negative : Bool) (n places : Nat) :=
  (if negative && n != 0 then "-" else "") ++ String.ofList (point places (digits n places))

def pad (width : Nat) (result : String) :=
  if result.length > width then "%" ++ result
  else String.ofList (List.replicate (width - result.length) ' ') ++ result

theorem field (v : Value) (places width : Nat) :
    Spec.fixedField v places width = pad width (signed v.negative (amount v places) places) := by
  have step (ds : List Char) : String.ofList (point places ds) =
      if places == 0 then String.ofList ds else
        String.ofList (ds.take (ds.length-places) ++ ['.'] ++ ds.drop (ds.length-places)) := by
    rw [point];split <;> rfl
  rw [signed,step]
  rfl

theorem integer (z : Int16) (places : Nat) :
    amount (.integer z) places = decimal .single (Spec.MBF.fromNat .single z.toInt.natAbs) places := by
  let n := z.toInt.natAbs
  change units n (0+places) = decimal .single (Spec.MBF.fromNat .single n) places
  rw [unitsLeft (by omega),show ((0 : Int)+places).toNat = places by omega]
  by_cases zero : n = 0
  · have eq : (decimalDigits .single (Spec.MBF.fromNat .single 0)).1 = 0 := by decide +kernel
    rw [zero,Nat.zero_mul,decimal]
    simp only [eq,unitsZero]
  have small : n ≤ 32768 := Interactive.Entry.Conversion.intBound z
  obtain ⟨k,le,width⟩ := Interactive.Entry.Display.digits16 (by omega : n ≤ 65535)
  have conv := Expression.Builtin.Str.scale_integer (by omega : 0 < n) small width le
  rw [decimal,conv]
  change n * 10^places = units (n * 10^(6-k)) ((k : Int)+1-7+places)
  rw [show (k : Int)+1-7+places = (places : Int)-↑(6-k : Nat) by omega,cancelPlaces]

end GWBasic.Proofs.Text.Print.Using
