import GWBasic.Proofs.Text.Statement.Invalid

/-! A function or operator in statement position is not a variable.
Read the whole spelling even when the next character is a type suffix. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive AArch64
open Spec (Code Token wordChar)
open Spec.Parser (splitStatement skipSeparators)
open Record (expandByte unpack)

variable {c : Char} {ds : List Char} {xs : Code}
variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

private theorem split_letters (all : ∀ d ∈ ds, wordChar d) (xs : Code) :
    splitStatement.split false false (ds.map Token.char ++ xs) =
      (ds.map Token.char ++ (splitStatement.split false false xs).1,
        (splitStatement.split false false xs).2) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have yes := all d (by simp)
    have colon : d ≠ ':' := fun eq => by subst d; contradiction
    have ap : d ≠ '\'' := fun eq => by subst d; contradiction
    have qt : d ≠ '"' := fun eq => by subst d; contradiction
    simp [splitStatement.split,colon,ap,qt,ih (fun a m => all a (by simp [m]))]

theorem split_name (all : ∀ d ∈ c :: ds, wordChar d) (xs : Code) :
    (splitStatement ((c::ds).map Token.char ++ xs)).1 =
      (c::ds).map Token.char ++ (splitStatement.split false false xs).1 := by
  have yes := all c (by simp)
  have ap : c ≠ '\'' := fun eq => by subst c; contradiction
  rw [List.map_cons,List.cons_append,splitStatement]
  · exact congrArg Prod.fst (split_letters all xs)
  all_goals simp [ap]

def nameOf (b : UInt8) : String :=
  ((Interpreter.textKeywords.find? (·.token.toUInt8 == b)).map (·.word)).getD ""

theorem invalid_name : ∀ b : UInt8, marker b → route b = .syntaxError →
    let s := nameOf b
    expandByte (Char.ofNat b.toNat) = spelling s ∧
    s.toList.head?.any Char.isAlpha = true ∧
    (∀ d ∈ s.toList, wordChar d) ∧
    Spec.textKeywords.contains s ∧ s ∉ commandNames := by decide +kernel

theorem reserved_error (cmd : Command w env)
    (start : normalized cmd.row = .char c :: xs) (big : 126 < c.toNat)
    (h : route c.toNat.toUInt8 = .syntaxError) : cmd.spec = cmd.error .syntaxError := by
  have ok := cmd.normal
  have legal := cmd.known
  have parsed := semantic cmd.ok
  rw [start] at ok legal parsed
  have mark := (legal c (by simp)).resolve_left (by omega)
  obtain ⟨expand,alpha,all,used,other⟩ := invalid_name c.toNat.toUInt8 mark h
  rw [char_code ok] at expand
  change skipSeparators cmd.row.source.body = expandByte c ++ unpack xs at parsed
  rw [expand] at parsed
  generalize nameOf _ = word at parsed alpha all used other
  change skipSeparators cmd.row.source.body = word.toList.map Token.char ++ unpack xs at parsed
  cases eq : word.toList with
  | nil => rw [eq] at alpha; contradiction
  | cons d ds =>
    rw [eq] at parsed all alpha
    have stmt := congrArg (fun ys => (splitStatement ys).1) parsed
    rw [split_name all] at stmt
    have id := spelled all (identifier_edge start big).split
    rw [← eq, String.ofList_toList] at id
    rw [eq] at id
    exact invalid_spec cmd stmt (reserved_invalid alpha id used other)

end GWBasic.Proofs.Text.Statement
