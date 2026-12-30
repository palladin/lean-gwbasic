import GWBasic.Proofs.Text.Expression.Builtin.Val.Result

/-! Connect the unsigned hexadecimal and octal scan to the GW-BASIC token parser. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}

open Spec.Parser (unsigned)
variable {base acc a : Nat}


def tokens (bs : List UInt8) := (chars bs).map fun c => Spec.Token.char c.toUpper

def magnitude (base acc : Nat) (bs : List UInt8) := (unsigned base acc (tokens bs)).1

def fromBase (base acc : Nat) (bs : List UInt8) : Spec.Action Value :=
  if magnitude base acc bs ≥ 65536 then throw (.basic .overflow)
  else pure (.integer (magnitude base acc bs).toInt16)

def decode (base : Nat) (b : UInt8) := Spec.Parser.digit base (.char (Char.ofNat b.toNat).toUpper)

theorem expand (clean : b ≠ 32) :
    magnitude base acc (b::bs) =
      match decode base b with
      | none => acc
      | some a => magnitude base (acc*base+a) bs := by
  have ne : (Char.ofNat b.toNat).toUpper ≠ ' ' :=
    (by decide +kernel : ∀ b : UInt8, b ≠ 32 → (Char.ofNat b.toNat).toUpper ≠ ' ') b clean
  unfold magnitude
  rw [show tokens (b::bs) = Spec.Token.char (Char.ofNat b.toNat).toUpper :: tokens bs from rfl,unsigned]
  unfold decode
  · cases Spec.Parser.digit base (.char (Char.ofNat b.toNat).toUpper) <;> rfl
  · simpa using ne

theorem monotone (basePositive : 1 ≤ base) (bs : List UInt8) (acc : Nat)
    (clean : 32 ∉ bs) : acc ≤ magnitude base acc bs := by
  induction bs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [expand (by intro eq;exact clean (by simp [eq]))]
    split
    · exact Nat.le_refl _
    · have h := Nat.mul_le_mul_left acc basePositive
      rw [Nat.mul_one] at h
      exact Nat.le_trans (by omega) (ih _ (by simp_all))

def header (tail : List UInt8) : Nat × List UInt8 :=
  match tail with
  | [] => (8,[])
  | b::bs =>
    if (Char.ofNat b.toNat).toUpper == 'H' then (16,bs)
    else if (Char.ofNat b.toNat).toUpper == 'O' then (8,bs)
    else (8,b::bs)

theorem source (bs : List UInt8) :
    Spec.Expression.valRadix (chars bs) = fromBase (header bs).1 0 (header bs).2 := by
  have result (base : Nat) (xs : List UInt8) :
      (do
        let (a,_) := unsigned base 0 (tokens xs)
        if a ≥ 65536 then throw (.basic .overflow)
        return Value.integer a.toInt16) = fromBase base 0 xs := by
    unfold fromBase magnitude
    cases unsigned base 0 (tokens xs) with
    | mk a rest => dsimp only;split <;> rfl
  cases bs with
  | nil => rfl
  | cons b bs =>
    unfold Spec.Expression.valRadix header
    rw [show chars (b::bs) = Char.ofNat b.toNat :: chars bs from rfl]
    by_cases h : ((Char.ofNat b.toNat).toUpper == 'H') = true
    · simp only [h,ite_true];exact result 16 bs
    by_cases o : ((Char.ofNat b.toNat).toUpper == 'O') = true
    · simp only [h,o,ite_true];exact result 8 bs
    simp only [h,o];exact result 8 (b :: bs)

end GWBasic.Proofs.Text.Expression.Builtin.Val
