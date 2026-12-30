import GWBasic.Proofs.Text.Scalar.Call

/-! Splitting off a following statement does not change the first identifier. The text interpreter excludes reserved names at a matching NEXT. -/

namespace GWBasic.Proofs.Text.Loop

open Interactive
open Control (Tail Tokens)
open Entry.Flow (head packed splitArgs split_cons space_free)
open Record (unpack)
open Statement (Fragment Rest delimiter)
open Expression (Input args)
open Defaults (alpha)
open Spec (Code Token spaces identifier textKeywords wordChar variable?)
open Spec.Session (typeLetter invalidCounter)
variable {r : Fragment} {xs ys zs : Code}

private theorem takes (xs : Code) :
    (splitArgs xs).1.takeWhile (Measure.matchesChar wordChar) = xs.takeWhile (Measure.matchesChar wordChar) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases test : Measure.matchesChar wordChar t
    · have h := split_cons (x:=t) xs (by rintro rfl;contradiction)
        (by rintro rfl;contradiction) (by rintro rfl;contradiction)
      rw [h]
      simp only [List.takeWhile_cons,test,ite_true,ih]
    · have h : Statement.separated (t::xs) := List.takeWhile_cons_of_neg test
      exact h.split.trans h.symm

private theorem typeSplit (xs : Code) :
    typeLetter (splitArgs xs).1 = none ↔ typeLetter xs = none := by
  have eq : (identifier (splitArgs xs).1).1 = (identifier xs).1 := congrArg Spec.expand (takes xs)
  cases xs with
  | nil => rfl
  | cons t xs =>
    rw [splitArgs,Spec.Parser.splitStatement.split] at eq ⊢
    split <;> rename_i test
    · simp at test
      rcases test with rfl|rfl <;> rfl
    · rw [ite_eq_right test] at eq
      split <;> rename_i test
      · simp at test
        subst t
        rfl
      rw [ite_eq_right test] at eq
      dsimp only at eq ⊢
      cases t with
      | char d =>
        rw [typeLetter,typeLetter,eq]
        cases d.isAlpha <;> cases textKeywords.contains (identifier (Token.char d :: xs)).1 <;> simp [guard]
      | _ => rfl

theorem noLetter (input : Input r xs) (bad : ¬ alpha (head xs)) :
    typeLetter (unpack xs) = none :=
  (typeSplit _).mp (Defaults.badLetter input.toTail input.aligned bad)

theorem letter (input : Input r xs) (good : alpha (head xs)) :
    typeLetter (unpack xs) ≠ none := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := Defaults.goodLetter input.toTail input.aligned good
  exact mt (typeSplit _).mpr (by rw [eq];simp)

private theorem invalid (xs : Code) :
    invalidCounter xs = true ↔ (splitArgs xs).1 ≠ [] ∧ typeLetter xs = none := by
  cases xs with
  | nil => exact iff_of_false (by decide) (fun h => h.1 rfl)
  | cons t xs =>
    cases t with
    | char d =>
      by_cases col : d = ':'
      · subst d;exact iff_of_false Bool.false_ne_true (fun h => h.1 rfl)
      by_cases quote : d = '\''
      · subst d;exact iff_of_false Bool.false_ne_true (fun h => h.1 rfl)
      have ne : (splitArgs (.char d::xs)).1 ≠ [] := by
        simp [splitArgs,Spec.Parser.splitStatement.split,col,quote]
      rw [invalidCounter,typeLetter]
      · cases d.isAlpha <;> cases textKeywords.contains (identifier (Token.char d :: xs)).1 <;> simp [guard,ne]
      all_goals intros; contradiction
    | _ => simp [invalidCounter,splitArgs,Spec.Parser.splitStatement.split,typeLetter]

theorem invalidCounter_iff (input : Input r xs) :
    invalidCounter (unpack xs) = true ↔ ¬delimiter (head xs) ∧ ¬alpha (head xs) := by
  rw [invalid,ne_eq,Control.Path.empty input.toTail.toTokens]
  exact and_congr_right (fun _ => ⟨fun h a => letter input a h,noLetter input⟩)

end GWBasic.Proofs.Text.Loop
