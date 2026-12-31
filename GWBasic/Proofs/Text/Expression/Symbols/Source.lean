import GWBasic.Proofs.Text.Expression.Symbols.Name

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Tokens)
open Interactive.Entry.Flow (head space_free size)
open Kraken.AArch64 (MachineData)
open Statement (Fragment)
open Spec (Code spaces Symbol NumericType)
open Spec.Session (perform)

variable {w : Spec.Workspace} {env : Runtime} {next : Int64} {loc : Option Nat} {t : CPU.State}
  {d e : MachineData} {a i : Nat} {r : Fragment} {xs ys : Code} {c : Char} {cs : List Char}
  {b : UInt8} {letter : Fin 26} {pending : Spec.Pending}

/-! Select the suffix immediately after the name. Spaces are skipped after this choice. -/

def explicit (b : UInt8) : Bool := b == 36 || b == 37 || b == 35 || b == 33

def defaultType (e : Spec.Environment) (i : Fin 26) : NumericType :=
  if e.doubles.contains (initial i) then .double else .single

def kind (d : NumericType) (b : UInt8) : Option NumericType :=
  if b = 36 then none else if b = 37 then some .integer else if b = 35 then some .double
  else if b = 33 then some .single else some d

def symbol (e : Spec.Environment) (i : Fin 26) (cs : List Char) (xs : Code) : Symbol :=
  ⟨name i cs,kind (defaultType e i) (head xs)⟩

def after (xs : Code) := if explicit (head xs) then xs.tail else xs

theorem suffixByte (b : UInt8) : explicit b = true ↔ b = 36 ∨ b = 37 ∨ b = 35 ∨ b = 33 := by
  revert b;decide +kernel

theorem suffix (h : Name r letter cs xs) :
    Input r (spaces (after xs)) ∧ Consumed (source letter cs xs) (spaces (after xs)) ∧
    Tokens (after xs) ∧ size (after xs) ≤ size xs := by
  have t := h.tail
  have old := h.used
  by_cases test : explicit (head xs)
  · obtain ⟨ys,e⟩ := Control.Path.symbol t.toTokens (b := head xs) rfl
      (by rcases (suffixByte _).mp test with eq|eq|eq|eq <;> rw [eq] <;> decide)
      (by rcases (suffixByte _).mp test with eq|eq|eq|eq <;> rw [eq] <;> decide)
    generalize hb : head xs = b at e test
    subst xs
    have ch : Screen.punctuation (Char.ofNat b.toNat) := by
      rcases (suffixByte _).mp test with rfl|rfl|rfl|rfl <;> decide
    have ready : Input r (.char (Char.ofNat b.toNat)::ys) :=
      ⟨t,h.aligned,by
        intro z bad
        rw [bad] at hb
        subst b;contradiction⟩
    rw [after,hb,ite_eq_left test,List.tail_cons]
    obtain ⟨valid,used,_⟩ := ready.punct ch
    exact ⟨valid,old.trans used,t.toTokens.tail,Nat.le_succ _⟩
  rw [after,ite_eq_right test]
  refine ⟨⟨t.spaced,h.aligned.spaces,space_free _⟩,?_,t.toTokens,Nat.le_refl _⟩
  refine ⟨?_,?_,(sameRest t.toTokens).trans old.next,old.taken.spaced⟩
  · rw [trimmed t.toTokens]
    exact Nat.lt_of_le_of_lt (List.dropWhile_suffix _).length_le old.shorter
  · have := t.toTokens.length
    have := old.bytes
    omega

/-! The symbolic reader implements Spec.symbol, including the default chosen by DEFDBL. -/

theorem spelling_eq (i : Fin 26) (cs : List Char) :
    ((String.ofList (spelling i cs)).take 40).copy = name i cs := by
  apply String.toList_inj.mp
  simp [name,String.toList_copy_take]

theorem read (h : Name r letter cs xs) (done : Action.Done (Symbol × Code)) :
    perform .terminal (env.state w pending) loc env (Spec.symbol (args (source letter cs xs))) done =
      done env (env.state w pending) (symbol env letter cs xs,args (spaces (after xs))) := by
  have t := h.tail.toTokens
  have id := h.read
  rw [h.split] at id ⊢
  rw [trimmed (suffix h).2.2.1]
  change perform _ _ _ _ (Spec.symbol (.char (initial letter) :: text cs (args xs))) _ = _
  change Spec.identifier (.char (initial letter) :: text cs (args xs)) = _ at id
  rw [Spec.symbol]
  simp only [alpha,id,Bool.eq_false_iff.mpr h.plain,Bool.not_false,spelling_eq]
  by_cases test : explicit (head xs)
  · rcases (suffixByte _).mp test with eq|eq|eq|eq
    all_goals
      obtain ⟨ys,rfl⟩ := Control.Path.symbol t eq
      simp only [symbol,kind,after,eq,List.tail_cons]
      rfl
  · have no := mt (suffixByte _).mpr test
    simp only [not_or] at no
    obtain ⟨a,b,c,d⟩ := no
    have dollar := mt (t.begins 36).mpr a
    have percent := mt (t.begins 37).mpr b
    have hash := mt (t.begins 35).mpr c
    have bang := mt (t.begins 33).mpr d
    rw [after,ite_eq_right test,symbol,kind,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]
    change ¬ ∃ ys, args xs = .char '$' :: ys at dollar
    change ¬ ∃ ys, args xs = .char '%' :: ys at percent
    change ¬ ∃ ys, args xs = .char '#' :: ys at hash
    change ¬ ∃ ys, args xs = .char '!' :: ys at bang
    split
    · rename_i eq;exact False.elim (dollar ⟨_,eq⟩)
    · rename_i eq;exact False.elim (percent ⟨_,eq⟩)
    · rename_i eq;exact False.elim (hash ⟨_,eq⟩)
    · rename_i eq;exact False.elim (bang ⟨_,eq⟩)
    · rfl

end GWBasic.Proofs.Text.Expression.Symbols
