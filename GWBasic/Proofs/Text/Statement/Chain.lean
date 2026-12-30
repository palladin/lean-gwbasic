import GWBasic.Proofs.Text.Statement.Names
import GWBasic.Proofs.Text.Control.Origin
import GWBasic.Proofs.Text.Statement.Command

/-! CHAIN is recognized before any arguments are evaluated. The
implemented DOS environment has no files. Both sides report the error. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive
open Interactive.Entry.Store.Extended (CodeOK tag)
open Record (unpack expandByte)
open Spec (Code Token identifier)
open Spec.Parser (skipSeparators splitStatement)

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

theorem separated.split {xs : Code} (h : separated xs) :
    separated (splitStatement.split false false xs).1 := by
  cases xs with
  | nil => exact h
  | cons t xs =>
    rw [splitStatement.split]
    split
    · rfl
    split
    · rfl
    unfold separated at h ⊢
    rw [List.takeWhile_cons] at h
    split at h
    · contradiction
    · rename_i no
      exact List.takeWhile_cons_of_neg no

def spelling (word : String) := word.toList.map Token.char

theorem spelled {ds : List Char} {xs : Code} (all : ∀ c ∈ ds, Spec.wordChar c)
    (stop : separated xs) :
    identifier (ds.map Token.char ++ xs) = (String.ofList ds, xs) := by
  have taken : (ds.map Token.char ++ xs).takeWhile (Measure.matchesChar Spec.wordChar) =
      ds.map Token.char := by
    induction ds with
    | nil => exact stop
    | cons c cs ih =>
      rw [List.map_cons, List.cons_append, List.takeWhile_cons_of_pos
        (show Measure.matchesChar Spec.wordChar (.char c) from all c (by simp)),
        ih (fun a m => all a (by simp [m]))]
  have name : Spec.expand (ds.map Token.char) = String.ofList ds := by
    apply String.toList_inj.mp
    rw [String.toList_ofList]
    clear all taken
    induction ds with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons,Spec.expand]; simp [String.toList_append,ih]
  change (Spec.expand ((ds.map Token.char ++ xs).takeWhile (Measure.matchesChar Spec.wordChar)),
    (ds.map Token.char ++ xs).drop ((ds.map Token.char ++ xs).takeWhile (Measure.matchesChar Spec.wordChar)).length) = _
  rw [taken,name,List.drop_left]

private theorem chain_tag {t : Token} {xs : Code} (ok : CodeOK (t::xs))
    (h : handler ((t :: xs).flatMap tokenBytes) = .fileError) :
    t = .char (Char.ofNat 164) := by
  simp only [handler,first_token] at h
  cases t with
  | keyword k => cases k <;> contradiction
  | char c =>
    have all : ∀ b : UInt8, (if b = 0 ∨ b = 39 then Handler.endLine else route b) = .fileError →
        b.toNat = 164 := by decide +kernel
    have code := char_code ok
    rw [all c.toNat.toUInt8 h] at code
    rw [code]
  | numeric v => cases v <;> contradiction
  | _ => contradiction

theorem chain_spec (cmd : Command w env) (h : handler (body cmd.row) = .fileError) :
    cmd.spec = cmd.error .file := by
  have parsed := semantic cmd.ok
  have ok := cmd.normal
  rw [physical cmd.ok] at h
  cases eq : normalized cmd.row with
  | nil => rw [eq] at h; contradiction
  | cons t xs =>
    rw [eq] at parsed ok h
    obtain rfl := chain_tag ok h
    have edge := (identifier_edge eq (by decide)).split
    change skipSeparators cmd.row.source.body = spelling "CHAIN" ++ unpack xs at parsed
    let tail := (splitStatement.split false false (unpack xs)).1
    have name : identifier (spelling "CHAIN" ++ tail) = ("CHAIN",tail) :=
      spelled (ds := "CHAIN".toList) (by decide) edge
    rw [Command.spec,Spec.Session.dispatch]
    dsimp only
    rw [parsed]
    generalize split : splitStatement (spelling "CHAIN" ++ unpack xs) = result
    have stmt : result.1 = spelling "CHAIN" ++ tail := by rw [← split]; rfl
    rw [stmt]
    simp only [name]
    rfl

theorem chain_correct {P : Invariant} (cmd : Direct w env packed) (h : handler (body cmd.row) = .fileError) :
    Matches (Related P) cmd.spec cmd.run := by
  have ready := cmd.here
  rw [h] at ready
  change Matches (Related P) cmd.command.spec _
  rw [chain_spec cmd.command h]
  exact (Control.Active.direct cmd.saved cmd.work ready).fileError cmd.pending (gas:=cmd.gas)
    (Nat.le_trans (by decide : 211 ≤ reserve) cmd.enough)

end GWBasic.Proofs.Text.Statement
