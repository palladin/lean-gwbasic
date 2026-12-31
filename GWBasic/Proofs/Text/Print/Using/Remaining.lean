import GWBasic.Spec.Numeric.Functions
import GWBasic.Proofs.Text.Expression.Builtin.Str.Integer

namespace GWBasic.Proofs.Text.Print.Using

open Spec (Value)
open Spec.MBF (Precision magnitude precision zeros decimalDigits)

variable {n k i places width : Nat} {e : Int} {v : Value} {p : Precision}

/-! Rounding at a fixed decimal place. The machine only needs the last discarded digit, even when the divisor would not fit in a register. -/

def discard (n k : Nat) := (n + 10^k/2) / 10^k

def units (n : Nat) (shift : Int) :=
  let divisor := 10^(-shift).toNat
  (n * 10^shift.toNat + divisor/2) / divisor

theorem unitsZero (e : Int) : units 0 e = 0 := by
  simp only [units,Nat.zero_mul,Nat.zero_add]
  exact Nat.div_eq_of_lt (Nat.div_lt_self (Nat.pow_pos (by decide)) (by decide))

theorem unitsLeft (h : 0 ≤ e) : units n e = n * 10^e.toNat := by
  simp [units,show (-e).toNat = 0 by omega]

theorem unitsRight (h : e ≤ 0) : units n e = discard n (-e).toNat := by
  simp [units,discard,show e.toNat = 0 by omega]

theorem lastDigit (n : Nat) :
    discard n 1 = if n % 10 < 5 then n/10 else n/10+1 := by
  change (n+5)/10 = _
  split <;> omega

theorem dropDigit (n k : Nat) : discard n (k+2) = discard (n/10) (k+1) := by
  unfold discard
  rw [Nat.pow_succ _ (k+1),Nat.mul_comm (10^(k+1)) 10,←Nat.div_div_eq_div_mul]
  have eq : 10 * 10^(k+1) / 2 = 10 * (10^(k+1) / 2) := by rw [Nat.pow_succ];omega
  rw [eq,Nat.add_mul_div_left _ _ (by decide)]

theorem noRounding (n k : Nat) : discard (n * 10^k) k = n := by
  rw [discard,Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  rw [Nat.div_eq_of_lt (Nat.div_lt_self (Nat.pow_pos (by decide)) (by decide)),Nat.zero_add]

theorem cancelPlaces (n k places : Nat) : units (n * 10^k) (places - (k : Int)) = n * 10^places := by
  by_cases le : k ≤ places
  · rw [unitsLeft (by omega),Nat.mul_assoc,←Nat.pow_add,show k+((places : Int)-k).toNat = places by omega]
  rw [unitsRight (by omega)]
  have sum : places+(-((places : Int)-k)).toNat = k := by omega
  have eq := noRounding (n * 10^places) (-((places : Int)-k)).toNat
  rw [Nat.mul_assoc,←Nat.pow_add,sum] at eq
  exact eq

/-! Factor the original fixed field into rounding, decimal point placement, sign and padding. Canonical decimal conversion also applies to an integer promoted to single precision. -/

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

/-! Read decimal digits from right to left, inserting a decimal point exactly when the final fractional digit is written. -/

def body (n places : Nat) := point places (digits n places)

theorem one (small : n < 10) : (toString n).toList = [n.digitChar] := by
  rw [Nat.toString_eq_ofList_toDigits,Nat.toDigits_of_lt_base small,String.toList_ofList]

theorem many (large : 10 ≤ n) :
    (toString n).toList = (toString (n / 10)).toList ++ [(n % 10).digitChar] := by
  rw [Nat.toString_eq_ofList_toDigits,Nat.toDigits_of_base_le (by decide) large,
    Nat.toString_eq_ofList_toDigits,String.toList_ofList,String.toList_ofList]

theorem pos (n : Nat) : 0 < (toString n).toList.length := by
  by_cases small : n < 10
  · rw [one small];simp
  rw [many (by omega),List.length_append,List.length_singleton]
  omega

theorem digits_zero (n : Nat) : digits n 0 = (toString n).toList := by
  dsimp only [digits]
  rw [show 0+1-(toString n).toList.length = 0 by have := pos n;omega]
  rfl

theorem digits_succ (n k : Nat) :
    digits n (k+1) = digits (n/10) k ++ [(n%10).digitChar] := by
  by_cases small : n < 10
  · rw [digits,digits,one small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,one (n:=0) (by decide)]
    simp only [List.length_singleton,Nat.add_sub_cancel,zeros,List.replicate_succ',List.append_assoc]
    rfl
  dsimp only [digits]
  rw [many (by omega),List.length_append,List.length_singleton,
    Nat.add_sub_add_right,List.append_assoc]

theorem body_zero (n : Nat) : body n 0 = (toString n).toList := by
  rw [body,digits_zero];rfl

theorem body_one (n : Nat) :
    body n 1 = body (n/10) 0 ++ ['.',(n%10).digitChar] := by
  rw [body_zero,body,digits_succ,digits_zero]
  simp [point]

theorem body_many (n k : Nat) :
    body n (k+2) = body (n/10) (k+1) ++ [(n%10).digitChar] := by
  rw [body,body,digits_succ]
  let ds := digits (n/10) (k+1)
  simp only [point,List.length_append,List.length_singleton,Nat.add_sub_add_right,
    beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero _),Bool.false_eq_true,ite_false]
  rw [List.take_append_of_le_length (Nat.sub_le ds.length (k+1)),
    List.drop_append_of_le_length (Nat.sub_le ds.length (k+1))]
  simp only [ds,List.append_assoc]

/-! The characters still to be written in the right-to-left digit loop. The loop must emit an integer digit even if the whole part is zero. -/

def live (n i places : Nat) := i ≤ places ∨ n ≠ 0

def remaining (n i places : Nat) :=
  if i ≤ places ∨ n ≠ 0 then body n (places-i) else []

def part (n i places : Nat) :=
  if i+1 = places then ['.',(n%10).digitChar] else [(n%10).digitChar]

theorem start (n places : Nat) : remaining n 0 places = body n places := by
  simp [remaining]

theorem done (h : ¬ live n i places) : remaining n i places = [] := ite_eq_right h

theorem nextDigit (h : live n i places) :
    remaining n i places = remaining (n/10) (i+1) places ++ part n i places := by
  unfold live at h
  rw [remaining,ite_eq_left h]
  by_cases lt : i+1 < places
  · obtain ⟨k,eq⟩ : ∃ k, places-i = k+2 := ⟨places-i-2,by omega⟩
    rw [eq,body_many,remaining,ite_eq_left (.inl (by omega)),show places-(i+1) = k+1 by omega,
      part,ite_eq_right (by omega)]
  by_cases eq : i+1 = places
  · rw [show places-i = 1 by omega,body_one,remaining,ite_eq_left (.inl (by omega)),
      show places-(i+1) = 0 by omega,part,ite_eq_left eq]
  rw [show places-i = 0 by omega,body_zero,part,ite_eq_right eq]
  by_cases small : n < 10
  · rw [one small,Nat.mod_eq_of_lt small,done (by unfold live;omega)];rfl
  rw [many (by omega),remaining,ite_eq_left (.inr (by omega)),show places-(i+1) = 0 by omega,body_zero]

theorem nonempty (h : live n i places) : 0 < (remaining n i places).length := by
  rw [nextDigit h,List.length_append,part]
  split <;> simp <;> omega

theorem bound (h : n < 10^90) (short : places ≤ 24) : (body n places).length ≤ 91 := by
  have count (k m : Nat) (lt : m < 10^(k+1)) : (toString m).toList.length ≤ k+1 := by
    induction k generalizing m with
    | zero => rw [one (by omega)];simp
    | succ k ih =>
      by_cases small : m < 10
      · rw [one small];simp
      rw [many (by omega),List.length_append,List.length_singleton]
      rw [Nat.pow_succ] at lt
      have := ih (m/10) (by omega)
      omega
  have len := count 89 n h
  have total : (digits n places).length ≤ 90 := by
    simp only [digits,zeros,List.length_append,List.length_replicate];omega
  unfold body point
  split
  · exact Nat.le_trans total (by decide)
  rw [List.length_append,List.length_append,List.length_singleton,List.length_take,List.length_drop]
  omega

end GWBasic.Proofs.Text.Print.Using
