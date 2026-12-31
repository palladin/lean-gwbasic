import GWBasic.Proofs.Text.Scalar.Invalid
import GWBasic.Proofs.Interactive.Expression.Scalar
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Text.Expression.Skip

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Tokens Tail)
open Interactive.Entry (Frame get_put)
open Interactive.Entry.Flow (packed head size space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (XReg)
open Spec (Code spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed)
open Defaults (alpha letter)
open Screen (Edge)

variable {xs ys : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}

/-! Numeric scalars use one uppercase letter followed by an optional adjacent %, # or !. Parsing a target consumes the same characters in the expanded and packed representations. -/

section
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

end

/-! The scalar routine checks A through Z, consumes the letter and peeks at its immediate suffix. The selected width gives the stride in the corresponding bank. -/

open Expression (Path)
open Control.Path (exec more)
open Entry.Flow.Expression.Scalar (suffix)

variable {s t : CPU.State} {last : Nat} {bs : List UInt8}

verify_text L.scalar .. L.doubleSlot_8

private def tests : List Entry.Test.Case := [⟨.lt,65,textpc%L.syntax⟩,⟨.ge,91,textpc%L.syntax⟩]
private theorem check : Entry.Test.Checks exec .X1 textpc%L.scalar_16 textpc%L.scalar tests := by
  text_chain L.scalar to L.scalar_16

theorem validate (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.scalar s
      (if alpha (head xs) then textpc%L.scalar_16 else textpc%L.syntax) t := by
  obtain ⟨t,fr,path⟩ := Path.test check s
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.scalar_16 (CPU.widen b) tests =
      if alpha b then textpc%L.scalar_16 else textpc%L.syntax := by decide +kernel
  rw [cur.head,eq] at path
  exact ⟨t,fr,path⟩

abbrev changes : List XReg := [.X1,.X4,.X15,.X19,.X20,.X27]
abbrev regs : List XReg := .X30 :: changes

theorem index (cur : Cursor last (packed (.char (letter i.val) :: xs)) s) :
    ∃ t, Frame s t changes ∧ Cursor last (packed xs) t ∧ t.get .X19 = .ofNat 64 i.val ∧
      Path 4 textpc%L.scalar_16 s textpc%L.scalar_32 t := by
  have sub : s.get .X1 - 65 = .ofNat 64 i.val := by
    rw [cur.head]
    exact (by decide +kernel : ∀ j : Fin 26, CPU.widen (letter j.val).toNat.toUInt8 - 65 =
      .ofNat 64 j.val) i
  let a := s.put .X19 (.ofNat 64 i.val)
  have f : Frame s a [.X19] := Frame.refl.put (by decide)
  have ptr := (Control.Reference.keep (bs:=(letter i.val).toNat.toUInt8 :: packed xs) cur f).next
  have p := steps% L.scalar_16 .. L.scalar_28 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,Entry.read_put,sub] at p
  refine ⟨Statement.fetchNext a,(f.weaken (by decide)).trans ((Statement.fetch_frame a).weaken (by decide)),
    ptr,?_,?_⟩
  · simp [Statement.fetchNext,a,get_put]
  · simpa only [Statement.fetchNext,a,get_put,reduceCtorEq,ite_false,Entry.read_put] using p

private def suffixes : List Entry.Test.Case := [⟨.eq,37,textpc%L.integerSlot⟩,⟨.eq,35,textpc%L.doubleSlot⟩]
private theorem choose : Entry.Test.Checks exec .X1 textpc%L.scalar_48 textpc%L.scalar_32 suffixes := by
  text_chain L.scalar_32 to L.scalar_48

def bank : NumericType → Int64
  | .integer => textpc%L.integerSlot
  | .single => textpc%L.scalar_48
  | .double => textpc%L.doubleSlot

theorem select (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.scalar_32 s
      (bank ((suffix (head xs)).getD .single)) t := by
  obtain ⟨t,fr,path⟩ := Path.test choose s
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.scalar_48 (CPU.widen b) suffixes =
      bank ((suffix b).getD .single) := by decide +kernel
  rw [cur.head,eq] at path
  exact ⟨t,fr,path⟩

end GWBasic.Proofs.Text.Scalar
