import GWBasic.Proofs.Text.Scalar.Invalid
import GWBasic.Proofs.Interactive.Expression.Scalar

/-! Numeric scalars use one uppercase letter followed by an optional adjacent %, # or !. Parsing a target consumes the same characters in the expanded and packed representations. -/

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live Tokens Tail SourceAt)
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas leading)
open Interactive.Entry.Flow (packed head size splitArgs space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Token spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed)
open Defaults (alpha letter)
open Screen (Edge)
variable {xs ys zs : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}

open Entry.Flow.Expression.Scalar (suffix)
open Expression (sameRest trimmed)
open Record (unpack)
open Entry.Flow (begins)

def after (xs : Code) := if (suffix (head xs)).isSome then xs.tail else xs

structure Parsed (r : Fragment) (xs ys : Code) (i : Fin 26) (kind : NumericType) : Prop where
  read : Spec.variable? (args xs) = some (name i kind,args ys)
  raw : Spec.variable? (unpack xs) = some (name i kind,unpack ys)
  used : Consumed xs ys
  tail : Tail r ys
  edge : Edge ys
  clean : ∀ ts, ys ≠ .char ' ' :: ts

private theorem implicitKind (h : Tokens xs) (c : Char) (adj : suffix (head xs) = none) :
    Spec.Parser.variableName c (args xs) = (⟨c,.single⟩,args (spaces xs)) ∧
    Spec.Parser.variableName c (unpack xs) = (⟨c,.single⟩,unpack (spaces xs)) := by
  rw [trimmed h,←h.source]
  constructor
  · rw [Spec.Parser.variableName]
    · intro ys e; rw [(h.begins 37).mpr ⟨ys,e⟩] at adj; contradiction
    · intro ys e; rw [(h.begins 35).mpr ⟨ys,e⟩] at adj; contradiction
    · intro ys e; rw [(h.begins 33).mpr ⟨ys,e⟩] at adj; contradiction
  · rw [Spec.Parser.variableName]
    · intro ys e; rw [(h.symbol 37).mp (by rw [e];rfl)] at adj; contradiction
    · intro ys e; rw [(h.symbol 35).mp (by rw [e];rfl)] at adj; contradiction
    · intro ys e; rw [(h.symbol 33).mp (by rw [e];rfl)] at adj; contradiction

private theorem adjacent (h : Tail r xs) (edge : Edge (spaces xs)) (adj : suffix (head xs) = some kind) :
    Input r (spaces xs.tail) ∧ Consumed xs (spaces xs.tail) ∧
    (∀ c, Spec.Parser.variableName c (args xs) = (⟨c,kind⟩,args (spaces xs.tail)) ∧
      Spec.Parser.variableName c (unpack xs) = (⟨c,kind⟩,unpack (spaces xs.tail))) := by
  have cases' : ∀ b : UInt8, ∀ k, suffix b = some k →
      (b = 37 ∧ k = .integer) ∨ (b = 35 ∧ k = .double) ∨ (b = 33 ∧ k = .single) := by
    intro b k eq
    unfold suffix at eq
    split at eq
    · cases eq;exact .inl ⟨by assumption,rfl⟩
    split at eq
    · cases eq;exact .inr (.inl ⟨by assumption,rfl⟩)
    split at eq
    · cases eq;exact .inr (.inr ⟨by assumption,rfl⟩)
    contradiction
  rcases cases' _ _ adj with ⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩
  all_goals
    obtain ⟨ys,rfl⟩ := Control.Path.symbol h.toTokens eq
    have read := Defaults.consumed h (by decide) (by decide) (by decide) (by decide)
    refine ⟨⟨read.tail.spaced,?_,space_free _⟩,
      Expression.consumedChar h.toTokens (Nat.lt_succ_self _) rfl,fun c => ?_⟩
    · rw [spaces,List.dropWhile_cons,ite_eq_right (by decide)] at edge
      exact (edge.punct (by decide)).spaces
    rw [List.tail_cons,trimmed read.tail.toTokens,←read.tail.source]
    exact ⟨rfl,rfl⟩

theorem parse (h : Input r xs) (ok : alpha (head xs)) :
    ∃ (i : Fin 26) (ys : Code), xs = .char (letter i.val) :: ys ∧
      Parsed r xs (spaces (after ys)) i ((suffix (head ys)).getD .single) := by
  obtain ⟨ys,j,small,_,read,edge,_⟩ := Defaults.goodLetter h.toTail h.aligned ok
  let i : Fin 26 := ⟨j,small⟩
  have eq : args xs = .char (letter i.val) :: args ys := read.high
  have next : rest ys = rest xs := (sameRest read.tail.toTokens).symm.trans read.next.symm
  have first := read.start
  subst xs
  have raw : Record.unpackToken (.char (letter j)) = [.char (letter j)] := by
    change Record.expandByte _ = _
    rw [Record.expandByte,ite_eq_left (by rw [Defaults.code small];omega)]
  have plain : unpack (.char (letter j)::ys) = .char (letter j)::unpack ys := by
    change Record.unpackToken _ ++ _ = _
    rw [raw];rfl
  have high : (letter j).isAlpha := Expression.Symbols.alpha i
  have consumed : Consumed (.char (letter j) :: ys) ys :=
    ⟨by rw [eq,List.length_cons];omega,Nat.lt_succ_self _,next,
      .one (by rw [eq,raw];rfl)⟩
  refine ⟨i,ys,rfl,?_⟩
  cases adj : suffix (head ys) with
  | none =>
    rw [after,adj,ite_eq_right (by decide)]
    obtain ⟨a,b⟩ := implicitKind read.tail.toTokens (letter j) adj
    refine ⟨?_,?_,⟨?_,?_,read.next.symm,consumed.taken.spaced⟩,read.tail.spaced,edge,space_free _⟩
    · rw [eq,Spec.variable?,ite_eq_left high,a];rfl
    · rw [plain,Spec.variable?,ite_eq_left high,b];rfl
    · rw [eq,trimmed read.tail.toTokens,List.length_cons]
      exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le
    · have := read.tail.toTokens.length
      exact Nat.lt_of_le_of_lt (by omega : size (spaces ys) ≤ size ys) consumed.bytes
  | some k =>
    simp only [after,adj,Option.isSome_some,↓reduceIte]
    obtain ⟨after',used,e⟩ := adjacent read.tail edge adj
    refine ⟨?_,?_,consumed.trans used,after'.toTail,.inl after'.aligned,after'.trimmed⟩
    · rw [eq,Spec.variable?,ite_eq_left high,(e _).1];rfl
    · rw [plain,Spec.variable?,ite_eq_left high,(e _).2];rfl

end GWBasic.Proofs.Text.Scalar
