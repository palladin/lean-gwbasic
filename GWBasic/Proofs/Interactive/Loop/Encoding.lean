import GWBasic.Proofs.Interactive.Control.SkipToken

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Value)
open Store (CodeOK tag)

variable {m : CPU.State} {xs ys : Code} {v : Value} {x : Token} {j i : Nat} {y : Token}
  {a b : List UInt8}

private theorem next (a n : Nat) :
    littleEndian a (n+1) = a.toUInt8 :: littleEndian (a/256) n := by
  rw [littleEndian,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.mul_zero,Nat.shiftRight_zero,littleEndian]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.mul_succ, Nat.add_comm (8*i),Nat.shiftRight_add]
  rw [Nat.shiftRight_eq_div_pow a 8]

private theorem recover (n : Nat) (left : i < 256^n) (right : j < 256^n)
    (eq : littleEndian i n = littleEndian j n) : i = j := by
  induction n generalizing i j with
  | zero => simp at left right; omega
  | succ n ih =>
    rw [next,next,List.cons.injEq] at eq
    rw [Nat.pow_succ] at left right
    have div := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr left)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr right) eq.2
    have rem : i%256 = j%256 := congrArg UInt8.toNat eq.1
    omega

private theorem numeric_injective {v w : Value}
    (eq : tokenBytes (.numeric v) = tokenBytes (.numeric w)) : v = w := by
  cases v with
  | integer a =>
    cases w with
    | integer b =>
      have same := UInt16.toNat_inj.mp (recover 2 a.toUInt16.toNat_lt b.toUInt16.toNat_lt
        (List.cons.inj eq).2)
      exact congrArg Value.integer (congrArg UInt16.toInt16 same)
    | _ => simp [tokenBytes,Value.kind] at eq
  | single a =>
    cases w with
    | single b =>
      have same := UInt32.toNat_inj.mp (recover 4 a.bits.toNat_lt b.bits.toNat_lt (List.cons.inj eq).2)
      exact congrArg (fun w => Value.single ⟨w⟩) same
    | _ => simp [tokenBytes,Value.kind] at eq
  | double a =>
    cases w with
    | double b =>
      have same := UInt64.toNat_inj.mp (recover 8 a.bits.toNat_lt b.bits.toNat_lt (List.cons.inj eq).2)
      exact congrArg (fun w => Value.double ⟨w⟩) same
    | _ => simp [tokenBytes,Value.kind] at eq

private theorem chars {c : Char} (ok : CodeOK (.char c :: xs)) (other : CodeOK (y::ys))
    (eq : tag (.char c) = tag y) : y = .char c := by
  have allowed := ok c (by simp)
  have code : (tag y).toNat = c.toNat := by rw [← eq]; exact Store.printable_byte allowed
  have char := (tag_char (b := tag y) other (by rw [code]; exact allowed.1)
    (by rw [code]; exact allowed.2)).mp rfl
  rwa [code,Char.ofNat_toNat] at char

theorem token (left : CodeOK (x::xs)) (right : CodeOK (y::ys))
    (eq : tag x = tag y) :
    (tokenBytes x).length = (tokenBytes y).length ∧ (tokenBytes x = tokenBytes y → x = y) := by
  cases x with
  | char c => rw [chars left right eq]; exact ⟨rfl,fun _ => rfl⟩
  | keyword k =>
    rw [(tag_keyword (k := k) right).mp eq.symm]; exact ⟨rfl,fun _ => rfl⟩
  | octal | hex | numeric =>
    cases y with
    | char c => exact False.elim (by cases chars right left eq.symm)
    | keyword k => exact False.elim (by cases (tag_keyword (k := k) left).mp eq)
    | numeric w =>
      first
      | rename_i v
        refine ⟨?_,fun h => congrArg Token.numeric (numeric_injective h)⟩
        cases v <;> cases w <;> first | rfl | simp [tag,tokenBytes,Value.kind] at eq
      | cases w <;> simp [tag,tokenBytes,Value.kind] at eq
    | hex | octal =>
      first
      | exact ⟨rfl,fun _ => rfl⟩
      | contradiction
      | rename_i v; cases v <;> simp [tag,tokenBytes,Value.kind] at eq

private theorem bytes_equal (h : bytesAt m i a) (k : bytesAt m i b)
    (len : a.length = b.length) : a = b := by
  apply List.ext_getElem len
  intro j hj hk
  exact (h j hj).symm.trans (k j hk)

/-- Numeric payloads may contain arbitrary zeroes or keyword bytes.
The tag fixes the payload width before the next token is compared. -/
theorem uniqueOfToken {Good : Code → Prop}
    (tail : ∀ {x : Token} {xs : Code}, Good (x::xs) → Good xs)
    (zero : ∀ {xs}, Good xs → (head xs = 0 ↔ xs = []))
    (inj : ∀ {x y : Token} {xs ys : Code}, Good (x::xs) → Good (y::ys) → tag x = tag y →
      (tokenBytes x).length = (tokenBytes y).length ∧ (tokenBytes x = tokenBytes y → x = y))
    (left : Good xs) (right : Good ys)
    (a : bytesAt m i (packed xs ++ [0])) (b : bytesAt m i (packed ys ++ [0])) : xs = ys := by
  have read : ∀ {i : Nat} {xs : Code}, bytesAt m i (packed xs ++ [0]) → m.read (.ofNat 64 i) = head xs := by
    intro i xs h
    unfold head
    cases eq : packed xs <;> rw [eq] at h <;> exact (bytesAt.cons.mp h).1
  induction xs generalizing i ys with
  | nil => exact ((zero right).mp ((read b).symm.trans (read a))).symm
  | cons x xs ih =>
    have eq := (read a).symm.trans (read b)
    cases ys with
    | nil => exact (zero left).mp eq
    | cons y ys =>
      rw [head_cons,head_cons] at eq
      obtain ⟨len,injective⟩ := inj left right eq
      rw [packed,List.flatMap_cons,List.append_assoc,bytesAt.append] at a b
      have same := injective (bytes_equal a.1 b.1 len)
      subst y
      exact congrArg (x :: ·) (ih (tail left) (tail right) a.2 b.2)

theorem unique (left : CodeOK xs) (right : CodeOK ys)
    (a : bytesAt m i (packed xs ++ [0])) (b : bytesAt m i (packed ys ++ [0])) : xs = ys :=
  uniqueOfToken CodeOK.tail head_zero token left right a b

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
