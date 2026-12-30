import GWBasic.Proofs.Text.Expression.Builtin.Str.Padding

/-! STR$ uses the floating formatter even on an integer. Prove that conversion and decimal formatting give its exact magnitude. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

theorem scale_integer (pos : 0 < n) (small : n ≤ 32768) (width : Width n k) (le : k ≤ 4) :
    decimalDigits .single (fromNat .single n) = (n * 10^(6-k),(k : Int)) := by
  let x := fromNat .single n
  have h : Exact n x := initial pos small
  have cap := h.exponent (by omega)
  have no : ¬ greater x (below .single 7) = true := by
    rw [show below .single 7 = ⟨2559999744,152⟩ by decide +kernel]
    simp [greater];omega
  have low : 10^k ≤ n := by
    rcases width.lower with e|lt
    · subst k;exact pos
    exact lt
  obtain ⟨y,step,exact'⟩ := up (k := k) (j := 6-k) h 56 (by omega) (by omega)
    (by rw [show 6-(6-k) = k by omega];exact low)
    (by rw [show 6-(6-k) = k by omega];exact width.upper)
  rw [show (((6-k : Nat) : Int)+ ↑k) = 6 by omega] at step
  change decimalDigits .single x = _
  unfold decimalDigits
  rw [scaleDown,show Precision.single.digits = 7 from rfl,ite_eq_right no]
  simp only [show ((7 : Nat) : Int) - 1 = 6 from rfl,show 7-1 = 6 from rfl,
    h.rounded,step,exact'.rounded,exact'.nearest]

theorem render_integer {bits : Nat} (value : unpack .single bits = fromNat .single n)
    (small : n ≤ 32768) : Spec.MBF.render .single bits false = toString n := by
  by_cases zero : n = 0
  · rw [zero] at value ⊢
    rw [Spec.MBF.render,value]
    rfl
  have pos : 0 < n := by omega
  have nz : (fromNat .single n).m ≠ 0 := by have := (initial pos small).lower;omega
  obtain ⟨k,le,width⟩ := digits16 (by omega : n ≤ 65535)
  have len : (toString n).toList.length = k+1 := by rw [String.length_toList,width.count]
  obtain ⟨digits,body⟩ := fixed_integer _ len
  have fmt := scale_integer pos small width le
  have seven : ((toString n).toList ++ zeros (6-k)).length = 7 := by
    rw [List.length_append,len,zeros,List.length_replicate];omega
  rw [Spec.MBF.render,value,ite_eq_right (mt beq_iff_eq.mp nz),fmt]
  simp only [zeros_added pos,Precision.digits,seven,Nat.sub_self,show zeros 0 = [] from rfl,
    List.nil_append]
  have trimEq := trim_zeros (toString n).toList (6-k)
  unfold trimmed at trimEq
  rw [trimEq]
  unfold trimmed at body digits
  simp at digits
  rw [ite_eq_right (by simp;omega),body,ite_eq_right (by simp;omega),String.ofList_toList]
  simp

theorem promote {neg : Bool} (small : n ≤ 32768) :
    (Spec.MBF.pack .single neg (fromNat .single n)).magnitudeText = toString n := by
  let x := fromNat .single n
  have step (bits : Nat) : unpack .single bits = x → Spec.MBF.render .single bits false = toString n :=
    fun h => render_integer h small
  by_cases zero : n = 0
  · subst n;cases neg <;> decide +kernel
  have h : Exact n x := initial (by omega) small
  have := h.aligned
  have := h.lo
  have := h.hi
  have := h.lower
  have := h.upper
  change (Spec.MBF.pack .single neg x).magnitudeText = _
  simp only [Spec.MBF.pack,Precision.width,Value.magnitudeText]
  apply step
  have nz : x.m ≠ 0 := by omega
  have ne : ¬x.e ≤ 0 := by omega
  have read (y : Magnitude) (ok : Normal .single y.m) (pos : 0 < y.e) (hi : y.e ≤ 255)
      (aligned : y.m % 256 = 0) :
      unpack .single ((y.e.toNat * 16777216 + (if neg then 8388608 else 0) + y.m/256 % 8388608) % 4294967296) = y := by
    simp [Normal,Precision.width] at ok
    cases neg <;> simp [unpack, Precision.width] <;> split
    all_goals first | omega | cases y; simp at *; omega
  simpa [nz,ne] using read x ⟨h.lower,h.upper⟩ (by omega) (by omega) h.aligned

end GWBasic.Proofs.Text.Expression.Builtin.Str
