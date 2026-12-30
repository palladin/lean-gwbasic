import GWBasic.Proofs.Interactive.RadixPrefix

/-! The two radix paths agree with the source token, its normalized
digit spelling, and the remaining unconsumed characters. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Radix

open GWBasic.Core GWBasic.AArch64
open Reader (chars tokens)
open Spec.Tokenizer (radix radixDigit chunk nextMode)

theorem chars_injective {xs ys : List UInt8} (h : chars xs = chars ys) : xs = ys := by
  have eq : tokens xs = tokens ys := congrArg (List.map Spec.Token.char) h
  rw [← packed_chars xs, ← packed_chars ys, eq]

private theorem mapped_ne (xs ys : List UInt8) :
    (chars xs != chars ys) = (xs != ys) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, bne_iff_ne]
  exact ⟨fun ne eq => ne (congrArg chars eq), fun ne eq => ne (chars_injective eq)⟩

private def pick : List Char → Spec.Token × List Char
  | [] => (.octal, [])
  | c :: tail =>
    if c.toUpper == 'H' then (.hex, tail)
    else if c.toUpper == 'O' then (.octal, tail)
    else (.octal, c :: tail)

private theorem selected (xs : List UInt8) :
    pick (chars xs) = (base (isHex xs), chars (body xs)) := by
  cases xs with
  | nil => rfl
  | cons b tail =>
    have tests : ∀ b : UInt8, ((char b).toUpper == 'H') = (upper b == 72) ∧
        ((char b).toUpper == 'O') = (upper b == 79) := by decide +kernel
    change pick (char b :: chars tail) = _
    rw [pick, (tests b).1, (tests b).2]
    simp only [body, isHex, base, List.headD_cons, List.tail_cons]
    by_cases h : upper b = 72 <;> by_cases o : upper b = 79 <;> simp [h, o] <;> rfl

private def adjusted (hex : Bool) (xs : List Char) :=
  let rest := xs.dropWhile (· == '0')
  let more := rest.head?.any (radixDigit (base hex))
  if xs != rest && !more then '0' :: rest else rest

private theorem adjusted_chars (hex : Bool) (xs : List UInt8) :
    adjusted hex (chars xs) = chars (zeros hex xs) := by
  have drop : (chars xs).dropWhile (· == '0') = chars (xs.dropWhile (· == 48)) := by
    have eq : ((· == '0') ∘ fun b : UInt8 => Char.ofNat b.toNat) = (· == 48) := by
      funext b; exact char_is b 48
    rw [chars, List.dropWhile_map, eq]; rfl
  have more (xs : List UInt8) : (chars xs).head?.any (radixDigit (base hex)) =
      digit hex (xs.headD 0) := by
    cases xs with
    | nil => exact (empty_digit hex).symm
    | cons => rfl
  unfold adjusted zeros
  rw [drop]
  dsimp only
  rw [more, mapped_ne]
  split <;> rfl

theorem radix_spec (xs : List UInt8) :
    radix (chars xs) = (base (isHex xs), chars (zeros (isHex xs) (body xs))) := by
  have eq (text : List Char) : radix text =
      (let (tok, ys) := pick text
       let rest := ys.dropWhile (· == '0')
       let more := rest.head?.any (radixDigit tok)
       (tok, if ys != rest && !more then '0' :: rest else rest)) := by
    cases text <;> rfl
  rw [eq, selected, ← adjusted_chars]
  rfl

def spelling (xs : List UInt8) : Spec.Code := (chars xs).map fun c => .char c.toUpper

theorem spelling_bytes (xs : List UInt8) : (spelling xs).flatMap tokenBytes = xs.map upper := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change upper b :: (spelling xs).flatMap tokenBytes = _
    rw [ih]; rfl

theorem chunk_spec (xs : List UInt8) (target : Bool) :
    let hex := isHex xs
    let ys := zeros hex (body xs)
    let ds := ys.takeWhile (digit hex)
    chunk target (char 38) (chars xs) =
      (base hex :: spelling ds, chars (ys.drop ds.length), false) := by
  have read : chunk target (char 38) (chars xs) =
      ((Spec.Tokenizer.read '&' (chars xs)).1, (Spec.Tokenizer.read '&' (chars xs)).2, false) := by
    cases target <;> rfl
  rw [read, Spec.Tokenizer.read, radix_spec]
  dsimp only
  have take (hex : Bool) (xs : List UInt8) :
      (chars xs).takeWhile (radixDigit (base hex)) = chars (xs.takeWhile (digit hex)) := by
    rw [chars, List.takeWhile_map]
    rfl
  rw [take]
  simp only [spelling, chars, List.length_map, List.map_drop]

theorem zeros_length (hex : Bool) (xs : List UInt8) : (zeros hex xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    by_cases zero : b = 48
    · subst b; rw [zeros_next]; split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact Nat.le_refl _
    · rw [zeros_first _ zero]; exact Nat.le_refl _

theorem correct : Handler pc%L.basedPrefix := by
  intro w n i b xs out target s gas reserve h pc _ enough
  have which : ∀ b : UInt8, tokenPC b = pc%L.basedPrefix → b = 38 := by decide +kernel
  obtain rfl := which b pc
  unfold allowance at enough
  rw [List.length_cons] at enough
  obtain ⟨k, rfl⟩ := splitGas gas 18
  obtain ⟨j, g, t, left, ready, reg, run⟩ := consume_prefix h k
  let hex := isHex xs
  let ys := zeros hex (body xs)
  let ds := ys.takeWhile (digit hex)
  have length := body_length xs
  have room : reserve + 4 + allowance (body xs) + 19 ≤ g := by unfold allowance; omega
  have normalized := skip ready hex reg room
  have shorter : (ys.drop ds.length).length ≤ xs.length :=
    Nat.le_trans (by rw [List.length_drop]; exact Nat.sub_le _ _) (Nat.le_trans (zeros_length hex _) length)
  refine ⟨base hex :: spelling ds, ys.drop ds.length, false, shorter, chunk_spec _ _, _,
    exec (k + 18) pc%L.basedPrefix s, Or.inl rfl, ?_, rfl⟩
  rw [run, List.flatMap_cons, marker_code, spelling_bytes,
      show nextMode target (char 38) (base hex :: spelling ds) (chars (ys.drop ds.length)) = target by cases hex <;> rfl]
  simpa only [Stopped, List.append_assoc, List.singleton_append] using normalized

end Radix
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
