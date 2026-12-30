import GWBasic.Proofs.Text.Screen.Initial

/-! Recover the one-byte code of a reserved name read by the source
parser. This also rules out recognizing ON in a longer name like ONLY. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text CodeOK)
open Interactive.Entry.Flow (splitArgs split_cons split_spaces head packed)
open Spec (Code Token wordChar identifier spaces)
open Spec.Tokenizer
open Statement (Fragment normalized spelling separated)
open Record (unpack unit)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

def named (xs : Code) := identifier (splitArgs (unpack xs)).1

private theorem alpha_id (h : (identifier xs).1.toList.head?.any Char.isAlpha) :
    ∃ c cs, xs = .char c :: cs ∧ c.isAlpha := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    cases t with
    | char d =>
      refine ⟨d,xs,rfl,?_⟩
      change ((Spec.expand ((Token.char d :: xs).takeWhile (Measure.matchesChar Spec.wordChar))).toList.head?.any Char.isAlpha) = true at h
      rw [List.takeWhile_cons] at h
      split at h
      · rename_i yes
        have ne : d ≠ ':' := fun eq => by subst d; contradiction
        simpa [Spec.expand,String.toList_append,ne] using h
      · contradiction
    | _ => contradiction

theorem alpha_name (h : (named xs).1.toList.head?.any Char.isAlpha) :
    ∃ c cs, unpack xs = .char c :: cs ∧ c.isAlpha := by
  obtain ⟨a,bs,eq,alpha⟩ := alpha_id (xs := (splitArgs (unpack xs)).1) h
  unfold splitArgs at eq
  cases first : unpack xs with
  | nil => rw [first] at eq;contradiction
  | cons t ts =>
    rw [first,Spec.Parser.splitStatement.split] at eq
    split at eq; · contradiction
    split at eq; · contradiction
    exact ⟨a,ts,by rw [(List.cons.inj eq).1],alpha⟩

private theorem split_letters {ds : List Char} (all : ∀ d ∈ ds, wordChar d) (xs : Code) :
    splitArgs (ds.map Token.char ++ xs) =
      (ds.map Token.char ++ (splitArgs xs).1, (splitArgs xs).2) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have yes := all d (by simp)
    rw [List.map_cons,List.cons_append,split_cons,ih (fun a m => all a (by simp [m]))]
    · rfl
    all_goals intro bad; cases bad;contradiction

theorem readSpelling {ds : List Char} (all : ∀ d ∈ ds, wordChar d) (sep : separated ys) :
    identifier (splitArgs (ds.map Token.char ++ ys)).1 =
      (String.ofList ds,(splitArgs ys).1) := by
  rw [split_letters all]
  exact Statement.spelled all sep.split

theorem nameChunk (ok : Text (c::cs)) (alpha : c.isAlpha) :
    chunk target c cs = ((word c cs).1,(word c cs).2,false) := by
  have check : ∀ d : UInt8, (Char.ofNat d.toNat).isAlpha →
      (Char.ofNat d.toNat).isDigit = false ∧ Char.ofNat d.toNat ≠ '.' ∧ Char.ofNat d.toNat ≠ '\'' ∧
        Char.ofNat d.toNat ≠ '"' ∧ Char.ofNat d.toNat ≠ '?' ∧ Char.ofNat d.toNat ≠ '&' := by decide +kernel
  specialize check c.toNat.toUInt8
  rw [Interactive.Entry.Store.printable_byte (ok c (by simp)),Char.ofNat_toNat] at check
  obtain ⟨digit,point,ap,qt,short,amp⟩ := check alpha
  simp [chunk,digit,point,Spec.Tokenizer.read,alpha]

theorem ordinary {d : Char} (alpha : d.isAlpha)
    (h : (word c cs).1 ++ ys = .char d :: xs) :
    word c cs = (((c::cs.takeWhile wordChar).map Char.toUpper).map Token.char,cs.dropWhile wordChar) := by
  dsimp only [word] at h ⊢
  generalize Spec.Keyword.read _ = kw at h ⊢
  cases kw with
  | some k =>
    cases k <;> try (have bad := (List.cons.inj h).1;contradiction)
    have colon : ':' = d := Token.char.inj (List.cons.inj h).1
    subst d;contradiction
  | none =>
    dsimp only at h ⊢
    split at h
    · have bad := (List.cons.inj h).1;contradiction
    · simp [Interactive.Entry.Flow.Lexical.drop_taken]

theorem compressed {name : String} {b : UInt8} (h : Aligned xs)
    (alpha : name.toList.head?.any Char.isAlpha) (tag : wordByte (spelling name) = some b)
    (read : (named xs).1 = name) :
    ∃ ys, xs = .char (Char.ofNat b.toNat) :: ys := by
  obtain ⟨d,ds,eq,letter⟩ := alpha_name (xs := xs) (by rw [read];exact alpha)
  obtain ⟨fuel,target,cs,ok,rfl⟩ := h
  cases fuel with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have nd : d.isDigit = false := by
        have both : ∀ a : UInt8, (Char.ofNat a.toNat).isAlpha → (Char.ofNat a.toNat).isDigit = false :=
          by decide +kernel
        by_cases small : d.toNat < 256
        · specialize both d.toNat.toUInt8
          rw [show d.toNat.toUInt8.toNat = d.toNat % 256 by rfl,Nat.mod_eq_of_lt small,Char.ofNat_toNat] at both
          exact both letter
        · exact Bool.eq_false_iff.mpr (fun bad => by have : d.toNat ≤ 57 := (Char.isDigit_iff_toNat.mp bad).2;omega)
      have a : c.isAlpha := by
        rcases initial ok eq nd (fun h => by rw [h] at letter;contradiction) with rfl|e
        · exact letter
        · rw [e,(Measure.upper c).1] at letter
          exact letter
      have chunkEq := nameChunk (target := target) ok a
      rw [Record.pack_inverse _ _ ok,scanLine.loop] at eq
      dsimp only at eq
      rw [chunkEq] at eq
      have wordEq := ordinary letter eq
      rw [wordEq] at chunkEq
      let chars := (c :: cs.takeWhile wordChar).map Char.toUpper
      have all : ∀ x ∈ chars, wordChar x := by
        intro x m
        obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
        rw [(Measure.upper y).2.1]
        rcases List.mem_cons.mp mem with rfl|m
        · simp [wordChar,a]
        · exact Interactive.Entry.Flow.Lexical.taken m
      have same : String.ofList chars = name := by
        rw [named,Record.pack_inverse _ _ ok,scanLine.loop] at read
        dsimp only at read
        rw [chunkEq] at read
        dsimp only at read
        generalize nextMode _ _ _ _ _ = next at read
        have endName : separated (scanLine.loop Spec.textKeywords k next (cs.dropWhile wordChar)).1 :=
          Measure.take_chars (ds := []) wordChar rfl rfl (fun a => (Measure.upper a).2.1)
            (by simp) (Measure.boundary k next _)
        rw [readSpelling all endName] at read
        exact read
      rw [←same,spelling,String.toList_ofList] at tag
      rw [Record.pack]
      dsimp only
      rw [chunkEq]
      dsimp only
      unfold unit
      rw [ite_eq_left a,tag]
      exact ⟨_,rfl⟩

end GWBasic.Proofs.Text.Screen
