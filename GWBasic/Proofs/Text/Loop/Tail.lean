import GWBasic.Proofs.Text.Loop.Identifier
import GWBasic.Proofs.Text.Loop.Search

/-! Only a comma can continue a NEXT list. A bad suffix is diagnosed after the last iteration, even if a reserved word expands to several letters. -/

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

open Entry.Flow.Loop (arguments leave)
open Spec.Parser (skipSeparators)

def Bad (xs : Code) :=
  ∀ pos stack st, leave pos xs stack st = Spec.report .terminal st pos.line .syntaxError

inductive After (r : Fragment) : Code → Code → Prop
  | more {xs : Code} (input : Input r (spaces xs)) (suf : List.IsSuffix (.char ','::xs) r.encoded.body)
      (a : Tokens xs) : After r (.char ','::xs) (.char ','::unpack xs)
  | done {xs ys : Code} (rest : Rest r xs (skipSeparators ys)) (nc : head xs ≠ 44)
      (advance : ∀ pos stack st, leave pos ys stack st =
        Spec.advance .terminal st {pos with body:=skipSeparators ys}) : After r xs ys
  | bad {xs ys : Code} (suf : List.IsSuffix xs r.encoded.body) (nc : head xs ≠ 44)
      (unfinished : ¬delimiter (head xs)) (invalid : Bad ys) : After r xs ys

theorem After.suffix (h : After r xs ys) : List.IsSuffix xs r.encoded.body := by
  cases h with
  | done rest => exact rest.suffix
  | more _ suf | bad suf => exact suf

private theorem bad {ts : Code} (nonempty : (splitArgs ts).1 ≠ [])
    (nc : ∀ cs, ts ≠ .char ',' :: cs) : Bad ts := by
  intro pos stack st
  rw [leave]
  · exact fun _ h => nc _ h
  all_goals intros;subst ts;exact nonempty rfl

theorem After.ofTail (h : Tail r xs) (a : Screen.Edge xs) : After r xs (unpack xs) := by
  by_cases comma : head xs = 44
  · obtain ⟨ts,eq⟩ := Control.Path.symbol h.toTokens comma
    change xs = .char ',' :: ts at eq
    subst xs
    have read := Defaults.consumed h (by decide) (by decide) (by decide) (by decide)
    exact .more ⟨read.tail.spaced,(a.punct (by decide)).spaces,space_free _⟩ h.suffix h.toTokens.tail
  by_cases done : delimiter (head xs)
  · have align : Screen.Aligned xs := by
      rcases a with ok|⟨c,cs,rfl,w⟩
      · exact ok
      have no : ∀ b : UInt8, delimiter b → ¬wordChar (Char.ofNat b.toNat) := by decide +kernel
      have impossible := no c.toNat.toUInt8 done
      rw [Statement.char_code h.ok] at impossible
      exact False.elim (impossible w)
    have rest := h.finish align done
    have eq := Statement.skip_source h.ok
    rw [rest.inverse] at eq
    rw [←eq] at rest
    refine .done rest comma ?_
    intro pos stack st
    have boundary := Entry.Flow.split_boundary_part ((Control.Path.empty h.toTokens).mpr done)
    generalize (splitArgs (unpack xs)).2 = more at boundary
    generalize unpack xs = ts at boundary ⊢
    cases boundary with
    | eol | comment | colon => rfl
  · exact .bad h.suffix comma done (Loop.bad (mt (Control.Path.empty h.toTokens).mp done)
      (fun cs eq => comma ((h.toTokens.symbol 44).mp (by rw [eq];rfl))))

private theorem alphaStart {v : Spec.Variable} (read : variable? xs = some (v,ys)) :
    ∃ d ds, xs = .char d :: ds ∧ d.isAlpha := by
  cases xs with
  | nil => contradiction
  | cons t ts =>
    cases t with
    | char d =>
      rw [variable?] at read
      split at read
      · exact ⟨_,_,rfl,by assumption⟩
      contradiction
    | _ => contradiction

private theorem notEmpty {d : Char} (w : wordChar d) (ts : Code) :
    (splitArgs (Token.char d::ts)).1 ≠ [] := by
  rw [split_cons _ (by intro eq;cases eq;contradiction) (by intro eq;cases eq;contradiction)
    (by intro eq;cases eq;contradiction)]
  simp

theorem noName (input : Input r xs) (h : ¬ alpha (head xs)) :
    After r xs (arguments (unpack xs)) := by
  unfold arguments
  cases read : variable? (unpack xs) with
  | none => exact After.ofTail input.toTail (.inl input.aligned)
  | some pair =>
    obtain ⟨v,ys⟩ := pair
    obtain ⟨a,as,first,letter⟩ := alphaStart read
    obtain ⟨d,ds,rfl,w⟩ := Scalar.leftover (noLetter input h) read
    refine .bad input.suffix ?_ ?_ (bad (notEmpty w ds) ?_)
    · intro eq
      obtain ⟨ts,tsEq⟩ := Control.Path.symbol input.toTail.toTokens eq
      rw [tsEq] at first
      change Token.char ',' :: unpack ts = _ at first
      have := Token.char.inj (List.cons.inj first).1
      subst a;contradiction
    · intro done
      have empty := (Control.Path.empty input.toTail.toTokens).mpr done
      rw [first] at empty
      exact notEmpty (by simp [wordChar,letter]) _ empty
    · intro cs eq;cases eq;contradiction

end GWBasic.Proofs.Text.Loop
