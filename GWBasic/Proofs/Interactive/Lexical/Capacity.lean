import GWBasic.Proofs.Interactive.Lexical.Decimal

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

namespace Lexical

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}

private theorem fields_size (q : Bool) (cs : List Char) :
    (dataFields q cs).1.length + (dataFields q cs).2.length = cs.length := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [dataFields]
    split
    · simp
    · have h := ih (if c == '"' then !q else q)
      simp only [List.length_cons]
      omega

private theorem spaced_size (h : spacedGoto cs = some ds) : ds.length ≤ cs.length := by
  unfold spacedGoto at h
  split at h <;> try contradiction
  rename_i more
  have le := (List.dropWhile_sublist (p := (· == ' ')) (l := more)).length_le
  split at h <;> try contradiction
  rename_i hx
  rw [hx, List.length_cons, List.length_cons] at le
  simp [guard] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rw [List.length_cons]
  omega

theorem word_size (c : Char) (cs : List Char) :
    weight (word c cs).1 + (word c cs).2.length ≤ cs.length + 1 := by
  have len := congrArg List.length (List.takeWhile_append_dropWhile (l := cs) (p := wordChar))
  rw [List.length_append] at len
  simp only [word, List.length_cons, List.drop_succ_cons, drop_taken]
  split
  · simp [tokenWeight]; omega
  · have := fields_size false (cs.dropWhile wordChar)
    simp only [weight_cons, tokenWeight, weight_chars]; omega
  · rename_i h
    unfold Keyword.read at h
    have test := List.find?_some h
    have same := beq_iff_eq.mp test
    have four := congrArg (fun s : String => s.toList.length) same
    simp only [String.toList_ofList, List.length_map, List.length_cons] at four
    change 4 = _ at four
    change 2 + (cs.dropWhile wordChar).length ≤ _
    omega
  · change 1 + (cs.dropWhile wordChar).length ≤ _
    omega
  · split
    · rename_i h
      split at h
      · have := spaced_size h
        change 1 + _ ≤ _
        dsimp only; omega
      · contradiction
    · simp only [String.toList_ofList, weight_chars, List.length_map, List.length_cons]; omega

private theorem quoted_size (cs : List Char) :
    weight (quoted cs).1 + (quoted cs).2.length = cs.length + 1 := by
  have len := congrArg List.length (List.takeWhile_append_dropWhile (l := cs) (p := (· != '"')))
  rw [List.length_append] at len
  simp only [quoted, drop_taken, weight_chars, List.length_append, List.length_cons]
  cases eq : cs.dropWhile (· != '"') <;> rw [eq] at len <;> simp at len ⊢ <;> omega

private theorem skip_zero (t : Token) (cs : List Char) :
    let rest := cs.dropWhile (· == '0')
    (if cs != rest && !rest.head?.any (radixDigit t) then '0' :: rest else rest).length ≤ cs.length := by
  have eq := List.takeWhile_append_dropWhile (p := (· == '0')) (l := cs)
  have len := congrArg List.length eq
  rw [List.length_append] at len
  dsimp only
  split
  · rename_i different
    have ne : cs.takeWhile (· == '0') ≠ [] := by
      intro empty
      rw [empty, List.nil_append] at eq
      simp [eq] at different
    have := List.length_pos_iff.mpr ne
    rw [List.length_cons]
    omega
  · omega

private theorem radix_size (cs : List Char) :
    tokenWeight (radix cs).1 = 1 ∧ (radix cs).2.length ≤ cs.length := by
  dsimp only [radix]
  split
  · rename_i c cs
    split
    · exact ⟨rfl, Nat.le_succ_of_le (skip_zero _ _)⟩
    split
    · exact ⟨rfl, Nat.le_succ_of_le (skip_zero _ _)⟩
    · exact ⟨rfl, skip_zero _ _⟩
  · exact ⟨rfl, skip_zero _ _⟩

private theorem base_size (cs : List Char) :
    weight (Spec.Tokenizer.read '&' cs).1 + (Spec.Tokenizer.read '&' cs).2.length ≤ cs.length + 1 := by
  obtain ⟨tag, le⟩ := radix_size cs
  have bound := (List.takeWhile_sublist (p := radixDigit (radix cs).1) (l := (radix cs).2)).length_le
  have chars (ds : List Char) : weight (ds.map (fun d => .char d.toUpper)) = ds.length := by
    simpa [List.map_map, Function.comp_def] using weight_chars (ds.map Char.toUpper)
  simp only [Spec.Tokenizer.read, weight_cons, tag, chars, List.length_drop]
  omega

private theorem read_size (c : Char) (cs : List Char) :
    weight (Spec.Tokenizer.read c cs).1 + (Spec.Tokenizer.read c cs).2.length ≤ cs.length + 1 := by
  unfold Spec.Tokenizer.read
  split
  · simp [tokenWeight, Nat.add_comm]
  · exact Nat.le_of_eq (quoted_size _)
  · change 1 + cs.length ≤ _; omega
  · exact base_size _
  · split
    · exact word_size _ _
    · change 1 + cs.length ≤ _; omega

theorem chunk_size (target : Bool) (c : Char) (cs : List Char) :
    weight (chunk target c cs).1 + (chunk target c cs).2.1.length ≤ cs.length + 1 := by
  dsimp only [chunk]
  split
  · exact decimal_size target (by assumption)
  · exact read_size _ _

theorem loop_size (fuel : Nat) (target : Bool) (cs : List Char)
    (reserved : List String := []) :
    weight (scanLine.loop reserved fuel target cs).1 ≤ cs.length := by
  induction fuel generalizing cs target with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases cs with
    | nil => exact Nat.zero_le _
    | cons c cs =>
      let part := chunk target c cs
      have le := ih (nextMode target c part.1 part.2.1 reserved) part.2.1
      rw [scanLine.loop, List.length_cons]
      dsimp only
      rw [weight_append]
      exact Nat.le_trans (Nat.add_le_add_left le _) (chunk_size target c cs)

end Lexical

/-- The tokenizer needs two source characters for any floating token.
This leaves room for the direct line while packing an INPUT reply. -/
theorem packedWeight (xs : Code) :
    (xs.flatMap tokenBytes).length ≤ 5 * weight xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have bound : (tokenBytes x).length ≤ 5 * tokenWeight x := by
      cases x with
      | numeric v => cases v <;> simp [tokenBytes, valueBytes, tokenWeight, littleEndian]
      | _ => exact (by decide : 1 ≤ 5 * 1)
    rw [List.flatMap_cons,List.length_append,weight_cons]
    omega

theorem sourceWeight {xs} (source : Source xs) : weight xs ≤ Core.capacity := by
  obtain ⟨bs, ok, rfl⟩ := source
  refine Nat.le_trans (Lexical.loop_size _ _ _) ?_
  unfold trim
  rw [List.length_reverse]
  refine Nat.le_trans (List.dropWhile_sublist _).length_le ?_
  rw [List.length_reverse, Reader.chars, List.length_map]
  exact ok.bound

theorem weight_le {xs ys : Code} (h : ys <:+ xs) : weight ys ≤ weight xs := by
  obtain ⟨pre, rfl⟩ := h
  rw [weight_append]; omega

structure Reach (xs : Code) : Prop where
  shape : Shape .code xs
  bound : weight xs ≤ Core.capacity

theorem Reach.first {xs : Code} (src : Source xs) : Reach xs :=
  ⟨sourceShape src, sourceWeight src⟩

theorem Reach.separators {xs : Code} (h : Reach xs) : Reach (Spec.Parser.skipSeparators xs) :=
  ⟨h.shape.separators, Nat.le_trans (weight_le (List.dropWhile_suffix _)) h.bound⟩

theorem Reach.spaces {xs : Code} (h : Reach xs) : Reach (Spec.spaces xs) :=
  ⟨h.shape.spaces, Nat.le_trans (weight_le (List.dropWhile_suffix _)) h.bound⟩

theorem Reach.tail {xs : Code} {x : Token} (h : Reach (x :: xs))
    (ordinary : Lexical.stepMode .code x = .code := by decide) : Reach xs :=
  ⟨by have step := h.shape.step; rwa [ordinary] at step, Nat.le_trans (weight_le (List.suffix_cons _ _)) h.bound⟩

end GWBasic.Proofs.Interactive.Entry.Flow
