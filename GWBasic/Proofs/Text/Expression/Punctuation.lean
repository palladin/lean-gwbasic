import GWBasic.Proofs.Text.Expression.Word

/-! A punctuation token ends a scanner chunk. After one letter
of an ordinary name, either a new chunk starts or another character
of that name follows immediately. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text)
open Spec (Code Token wordChar)
open Spec.Tokenizer
open Record (unpack unit)

variable {xs ys : Code} {c : Char}

def punctuation (c : Char) := "+-*/\\^=<>(),;$%#!".toList.contains c

theorem Aligned.punct (h : Aligned (.char c :: xs)) (test : punctuation c) : Aligned xs := by
  obtain ⟨k,target,cs,ok,eq⟩ := h
  cases k with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons d cs =>
      have chars : c ∈ "+-*/\\^=<>(),;$%#!".toList := List.contains_iff_mem.mp test
      have properties : c.toNat ≤ 126 ∧ c.isDigit = false ∧ c ≠ ':' ∧ c ≠ '.' ∧ c.isAlpha = false ∧
          c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ '?' ∧ c ≠ '&' := by
        have all : ∀ a ∈ "+-*/\\^=<>(),;$%#!".toList,
            a.toNat ≤ 126 ∧ a.isDigit = false ∧ a ≠ ':' ∧ a ≠ '.' ∧ a.isAlpha = false ∧
            a ≠ '\'' ∧ a ≠ '"' ∧ a ≠ '?' ∧ a ≠ '&' := by decide +kernel
        exact all c chars
      obtain ⟨small,digit,ne,point,alpha,ap,qt,short,amp⟩ := properties
      have same : unpack (Record.pack (k+1) target (d::cs)) = .char c :: unpack xs := by
        rw [←eq]; simp [unpack,Record.unpackToken,Record.expandByte,small]
      have id : d = c := by
        rcases initial ok same digit ne with a | b
        · exact a.symm
        · have rev : ∀ x : UInt8, punctuation (Char.ofNat x.toNat).toUpper →
              Char.ofNat x.toNat = (Char.ofNat x.toNat).toUpper := by decide +kernel
          specialize rev d.toNat.toUInt8
          rw [Interactive.Entry.Store.printable_byte (ok d (by simp)),Char.ofNat_toNat,←b] at rev
          exact rev test
      subst d
      have chunkEq : chunk target c cs = ([.char c],cs,false) := by
        simp [chunk,digit,point,Spec.Tokenizer.read,alpha]
      rw [Record.pack] at eq
      dsimp only at eq
      rw [chunkEq] at eq
      simp only [unit,alpha,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append] at eq
      exact ⟨_,_,_,ok.tail,(List.cons.inj eq).2⟩

def Edge (xs : Code) := Aligned xs ∨ ∃ d ds, xs = .char d :: ds ∧ wordChar d

theorem Edge.punct (e : Edge (.char c :: xs)) (test : punctuation c) : Aligned xs := by
  rcases e with h|⟨d,ds,eq,w⟩
  · exact h.punct test
  obtain rfl := Token.char.inj (List.cons.inj eq).1
  have all : ∀ a ∈ "+-*/\\^=<>(),;$%#!".toList, wordChar a = false := by decide +kernel
  exact False.elim (by rw [all _ (List.contains_iff_mem.mp test)] at w;contradiction)

theorem Aligned.name (h : Aligned (.char c :: xs)) (alpha : c.isAlpha)
    (small : c.toNat ≤ 126) : ∃ (ds : List Char) (ys : Code), xs = ds.map Token.char ++ ys ∧
      (∀ a ∈ ds, wordChar a) ∧ Aligned ys ∧ Statement.separated (unpack ys) := by
  obtain ⟨k,target,cs,ok,eq⟩ := h
  cases k with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons d ds =>
      have first : unpack (Record.pack (k+1) target (d::ds)) = .char c :: unpack xs := by
        rw [←eq];simp [unpack,Record.unpackToken,Record.expandByte,small]
      have nd : c.isDigit = false := by
        have both : ∀ a : UInt8, (Char.ofNat a.toNat).isAlpha → (Char.ofNat a.toNat).isDigit = false :=
          by decide +kernel
        specialize both c.toNat.toUInt8
        rw [show c.toNat.toUInt8.toNat = c.toNat % 256 by rfl,Nat.mod_eq_of_lt (by omega),Char.ofNat_toNat] at both
        exact both alpha
      have a : d.isAlpha := by
        rcases initial ok first nd (fun h => by rw [h] at alpha;contradiction) with rfl|e
        · exact alpha
        · rw [e,(Measure.upper d).1] at alpha
          exact alpha
      have chunkEq := nameChunk (target := target) ok a
      rw [Record.pack_inverse _ _ ok,scanLine.loop] at first
      dsimp only at first
      rw [chunkEq] at first
      rw [ordinary alpha first] at chunkEq
      have tail : Text (ds.dropWhile wordChar) := ok.tail.sub (List.dropWhile_subset _)
      rw [Record.pack] at eq
      dsimp only at eq
      rw [chunkEq] at eq
      dsimp only at eq
      unfold unit at eq
      rw [ite_eq_left a] at eq
      split at eq
      · generalize nextMode _ _ _ _ _ = mode at eq
        refine ⟨(ds.takeWhile wordChar).map Char.toUpper,_,(List.cons.inj eq).2,?_,
          ⟨_,_,_,tail,rfl⟩,?_⟩
        · intro ch mem
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
          rw [(Measure.upper a).2.1]
          exact Interactive.Entry.Flow.Lexical.taken ha
        · rw [Record.pack_inverse k _ tail]
          exact Measure.take_chars (ds := []) wordChar rfl rfl (fun a => (Measure.upper a).2.1)
            (by simp) (Measure.boundary k mode _)
      · rename_i b m
        have high := (Record.marker m).1
        have same := congrArg Char.toNat (Token.char.inj (List.cons.inj eq).1)
        rw [Interactive.Entry.Reader.char_code] at same
        omega

theorem Aligned.letter (h : Aligned (.char c :: xs)) (alpha : c.isAlpha)
    (small : c.toNat ≤ 126) : Edge (Spec.spaces xs) := by
  obtain ⟨ds,ys,rfl,word,tail,_⟩ := h.name alpha small
  cases ds with
  | nil => exact .inl tail.spaces
  | cons d ds =>
    have w := word d (by simp)
    have ne : Token.char d ≠ .char ' ' := fun e => by rw [Token.char.inj e] at w;contradiction
    rw [List.map_cons,List.cons_append,Spec.spaces,List.dropWhile_cons,ite_eq_right (by simpa using ne)]
    exact .inr ⟨_,_,rfl,w⟩

end GWBasic.Proofs.Text.Screen
