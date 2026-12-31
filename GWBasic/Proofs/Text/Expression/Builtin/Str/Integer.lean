import GWBasic.Proofs.Text.Expression.Builtin.Str.Exact

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude}

/-! Scaling to seven digits multiplies by ten without losing a bit at any of the required shifts. -/

theorem Exact.ten (h : Exact n x) (small : n < 1000000) : Exact (n*10) (x.timesTen .single) := by
  have := h.lower
  have := h.upper
  have := h.lo
  have hi := h.exponent small
  have align := h.aligned
  have quarter : x.m % 4 = 0 := by omega
  simp only [Magnitude.timesTen,Precision.width,quarter,bne_self_eq_false,Bool.false_eq_true,ite_false]
  by_cases carry : x.m + x.m / 4 ≥ 2^(24+8)
  all_goals simp only [carry,ite_false,ite_true]
  · have eq : n * 10 * 2^(160-(x.e+4)).toNat * 8 = x.m * 5 := by
      conv => rhs;rw [h.value,show (160-x.e).toNat = (160-(x.e+4)).toNat + 4 by omega,Nat.pow_add]
      rw [Nat.mul_right_comm n]
      simp only [Nat.mul_assoc]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega
  · have eq : n * 10 * 2^(160-(x.e+3)).toNat * 4 = x.m * 5 := by
      conv => rhs;rw [h.value,show (160-x.e).toNat = (160-(x.e+3)).toNat + 3 by omega,Nat.pow_add]
      rw [Nat.mul_right_comm n]
      simp only [Nat.mul_assoc]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

theorem up (h : Exact n x) (fuel : Nat) (room : j < fuel) (le : j ≤ 6)
    (lo : 10^(6-j) ≤ n) (hi : n < 10^(6-j+1)) :
    ∃ y, scaleUp .single (below .single 6) fuel x (j+k) = (y,(k : Int)) ∧ Exact (n * 10^j) y := by
  induction j generalizing x n fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have big : ¬ n < 1000000 := by exact Nat.not_lt.mpr lo
      rw [scaleUp,ite_eq_right (mt h.test.mp big)]
      exact ⟨x,by simp,by simpa using h⟩
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have small : n < 1000000 := Nat.lt_of_lt_of_le hi (show 10^(6-(j+1)+1) ≤ 10^6 from
        Nat.pow_le_pow_right (by decide) (by omega))
      rw [scaleUp,ite_eq_left (h.test.mpr small)]
      obtain ⟨y,step,exact'⟩ := ih (h.ten small) fuel (by omega) (by omega)
        (by rw [show 6-j=6-(j+1)+1 by omega,Nat.pow_succ];omega)
        (by rw [Nat.pow_succ,show 6-j=6-(j+1)+1 by omega];omega)
      refine ⟨y,?_,?_⟩
      · rw [show ((j+1 : Nat) : Int)+k-1 = j+(k : Int) by omega]
        exact step
      · rw [Nat.pow_succ',←Nat.mul_assoc]
        exact exact'

/-! Decimal scaling appends zeros. Removing trailing zeros and restoring the original field width recovers the integer spelling. -/

theorem zeros_added (pos : 0 < n) (j : Nat) :
    (toString (n * 10^j)).toList = (toString n).toList ++ zeros j := by
  induction j with
  | zero => simp [zeros]
  | succ j ih =>
    rw [Nat.toString_eq_ofList_toDigits,String.toList_ofList] at ih
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.toString_eq_ofList_toDigits,
      Nat.toDigits_of_base_le (by decide) (by have := Nat.mul_pos pos (Nat.pow_pos (n := j) (by decide : 0 < 10));omega),
      Nat.mul_div_cancel _ (by decide : 0 < 10),Nat.mul_mod_left,String.toList_ofList,
      ih,List.append_assoc]
    simp [zeros,List.replicate_succ',show Nat.digitChar 0 = '0' from rfl]

def trimmed (cs : List Char) := (cs.reverse.dropWhile (· == '0')).reverse

theorem trim (cs : List Char) : ∃ k, cs = trimmed cs ++ zeros k := by
  have split (xs : List Char) : ∃ k, xs = zeros k ++ xs.dropWhile (· == '0') := by
    induction xs with
    | nil => exact ⟨0,rfl⟩
    | cons c xs ih =>
      by_cases zero : c = '0'
      · subst c
        obtain ⟨k,eq⟩ := ih
        refine ⟨k+1,?_⟩
        simp only [zeros,List.replicate_succ,List.cons_append,List.dropWhile_cons,beq_self_eq_true,ite_true]
        exact congrArg (List.cons '0') eq
      · exact ⟨0,by simp [zeros,zero]⟩
  obtain ⟨k,eq⟩ := split cs.reverse
  exact ⟨k,by simpa [trimmed,zeros] using congrArg List.reverse eq⟩

theorem trim_zeros (cs : List Char) (k : Nat) : trimmed (cs ++ zeros k) = trimmed cs := by
  simp only [trimmed,zeros,List.reverse_append,List.reverse_replicate]
  rw [List.dropWhile_append_of_pos (by intro a h;rw [(List.mem_replicate.mp h).2];simp)]

theorem fixed_integer (cs : List Char) (count : cs.length = k+1) :
    (trimmed cs).length ≤ k+1 ∧ fixed (trimmed cs) (k+1 : Int) = String.ofList cs := by
  obtain ⟨j,eq⟩ := trim cs
  have len := congrArg List.length eq
  rw [List.length_append,zeros,List.length_replicate,count] at len
  refine ⟨by omega,?_⟩
  rw [fixed,ite_eq_right (by omega),ite_eq_left (by omega),show ((k : Int)+1).toNat-(trimmed cs).length = j by omega,
    ←eq]

/-! STR$ uses the floating formatter even on an integer. Prove that conversion and decimal formatting give its exact magnitude. -/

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
