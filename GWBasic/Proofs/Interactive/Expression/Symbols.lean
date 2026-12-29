import GWBasic.Proofs.Interactive.Expression.Priority

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Op spaces)
open Spec.Parser (operator?)
open Packed
open Store (CodeOK tag)

variable {n : Nat} {xs ys tail : Code} {x : Token} {op : Op}

/-- The only two-token operators are comparisons with different signs. -/
def combines (op : Op) (a b : UInt8) :=
  CPU.widen (priority op) = 36 ∧ (b = 60 ∨ b = 61 ∨ b = 62) ∧ b ≠ a

structure Symbol (x : Token) : Prop where
  size : (tokenBytes x).length = 1
  ordinary : Lexical.stepMode .code x = .code
  colon : x ≠ .char ':'
  quote : x ≠ .char '"'
  comment : x ≠ .char '\''

inductive Second (op : Op) (a : UInt8) : Code → Code → Prop where
  | one {xs : Code} (single : ¬ combines op a (head xs)) (value : CPU.widen a = opWord op) :
      Second op a xs xs
  | two {y : Token} {ys : Code} (sign : Symbol y) (pair : combines op a (tag y))
      (value : CPU.widen a + CPU.widen (tag y) = opWord op) :
      Second op a (y :: ys) (spaces ys)

inductive Symbols (op : Op) : Code → Code → Prop where
  | first {x : Token} {xs ys : Code} (sign : Symbol x) (prio : incoming (tag x) = CPU.widen (priority op))
      (second : Second op (tag x) (spaces xs) ys) : Symbols op (x :: xs) ys

private theorem unsplit (slice : (splitArgs xs).1 = x :: tail)
    (quote : x ≠ .char '"') : ∃ rest, xs = x :: rest ∧ (splitArgs rest).1 = tail := by
  cases xs with
  | nil => contradiction
  | cons y ys =>
    rw [splitArgs,Spec.Parser.splitStatement.split] at slice
    split at slice
    · contradiction
    split at slice
    · contradiction
    dsimp only at slice
    obtain ⟨rfl,rfl⟩ := List.cons.inj slice
    exact ⟨ys,rfl,by simp [quote, splitArgs]⟩

private def ReadsOp (xs : Code) (n : Nat) (op : Op) (tail : Code) : Prop :=
  rank op = n ∧ tail.length < (splitArgs xs).1.length ∧
  ∃ ys, Symbols op xs ys ∧ (splitArgs ys).1 = spaces tail

private theorem simple (level : n = rank op) (slice : (splitArgs xs).1 = x :: tail)
    (sym : Symbol x) (notRel : CPU.widen (priority op) ≠ 36)
    (prio : incoming (tag x) = CPU.widen (priority op)) (value : CPU.widen (tag x) = opWord op) :
    ReadsOp xs n op tail := by
  refine ⟨level.symm,by rw [slice]; simp,?_⟩
  obtain ⟨rest,rfl,eq⟩ := unsplit slice sym.quote
  exact ⟨spaces rest,.first sym prio (.one (fun c => notRel c.1) value),by rw [split_spaces]; simp [eq]⟩

private theorem doubleSign {args : Code} {y : Token} (level : n = rank op)
    (slice : (splitArgs xs).1 = x :: args) (other : spaces args = y :: tail)
    (left : Symbol x) (right : Symbol y)
    (prio : incoming (tag x) = CPU.widen (priority op))
    (pair : combines op (tag x) (tag y)) (value : CPU.widen (tag x) + CPU.widen (tag y) = opWord op) :
    ReadsOp xs n op tail := by
  have le : (spaces args).length ≤ args.length := (List.dropWhile_sublist _).length_le
  rw [other,List.length_cons] at le
  refine ⟨level.symm,by rw [slice,List.length_cons]; omega,?_⟩
  obtain ⟨rest,rfl,eq⟩ := unsplit slice left.quote
  have eq' : (splitArgs (spaces rest)).1 = y :: tail := by rw [split_spaces]; simp only [eq, other]
  obtain ⟨after,sign,last⟩ := unsplit eq' right.quote
  refine ⟨spaces after,.first left prio ?_,by rw [split_spaces]; simp [last]⟩
  rw [sign]
  exact .two right pair value

private theorem singleSign (ok : CodeOK xs) (level : n = rank op)
    (slice : (splitArgs xs).1 = x :: tail) (sym : Symbol x)
    (prio : incoming (tag x) = CPU.widen (priority op)) (value : CPU.widen (tag x) = opWord op)
    (no : ∀ b : UInt8, b = 60 ∨ b = 61 ∨ b = 62 → b ≠ tag x →
      ∀ more, spaces tail ≠ .char (Char.ofNat b.toNat) :: more) : ReadsOp xs n op (spaces tail) := by
  have le : (spaces tail).length ≤ tail.length := (List.dropWhile_sublist _).length_le
  refine ⟨level.symm,by rw [slice,List.length_cons]; omega,?_⟩
  obtain ⟨rest,rfl,eq⟩ := unsplit slice sym.quote
  have after : (splitArgs (spaces rest)).1 = spaces tail := by rw [split_spaces]; simp only [eq]
  refine ⟨spaces rest,.first sym prio (.one ?_ value),by rw [spaces_twice,after]⟩
  rintro ⟨_,rel,diff⟩
  apply no _ rel diff ((splitArgs (spaces rest).tail).1)
  have chars := ok.tail.sub (show spaces rest ⊆ rest from List.dropWhile_subset _)
  generalize hb : head (spaces rest) = b at rel ⊢
  have range : 32 ≤ b.toNat ∧ b.toNat ≤ 126 := by rcases rel with rfl|rfl|rfl <;> decide
  obtain ⟨more,hm⟩ := (head_char chars range.1 range.2).mp hb
  rw [← after,hm]
  rw [split_cons _ (by rcases rel with rfl|rfl|rfl <;> decide)
    (by rcases rel with rfl|rfl|rfl <;> decide) (by rcases rel with rfl|rfl|rfl <;> decide)]
  rfl

theorem readSymbols (ok : CodeOK xs) (found : operator? (n+1) (splitArgs xs).1 = some (op,tail)) :
    rank op = n ∧ tail.length < (splitArgs xs).1.length ∧
    ∃ ys, Symbols op xs ys ∧ (splitArgs ys).1 = spaces tail := by
  change ReadsOp xs n op tail
  generalize slice : (splitArgs xs).1 = args at found
  unfold operator? at found
  split at found <;> try contradiction
  all_goals first
    | (obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
       refine simple ?_ slice ?_ ?_ rfl rfl
       · simp [rank]; omega
       · constructor <;> decide
       · decide)
    | skip
  dsimp only at found
  split at found <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
  all_goals first
    | (rename_i sign
       refine doubleSign ?_ slice sign ?_ ?_ rfl ?_ rfl
       · simp [rank]; omega
       · constructor <;> decide
       · constructor <;> decide
       · unfold combines; decide)
    | (refine singleSign ok ?_ slice ?_ rfl rfl ?_
       · simp [rank]; omega
       · constructor <;> decide
       intro b rel ne
       rcases rel with rfl|rfl|rfl <;> first | exact absurd rfl ne | assumption)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
