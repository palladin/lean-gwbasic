import GWBasic.Proofs.Text.Expression.Symbols.Name

/-! Select the suffix immediately after the name. Spaces are skipped after this choice. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}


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

end GWBasic.Proofs.Text.Expression.Symbols
