import GWBasic.Proofs.Text.Statement.EndLine

/-! END, SYSTEM, NEW and STOP take no arguments. A colon or comment
starts a suffix outside the statement. A reserved word is never empty. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (CodeOK tag tag_ok)
open Interactive.Entry (afterSpaces)
open Interactive.Entry.Flow (splitArgs parse_command)
open Spec (Code Token Keyword)
open Record (unpack unpackToken)

def delimiter (b : UInt8) := b = 0 ∨ b = 39 ∨ b = 58

instance (b : UInt8) : Decidable (delimiter b) := by unfold delimiter; infer_instance

variable {xs : Code} {t : Token}

theorem delimiter_tag (ok : CodeOK (t::xs)) :
    delimiter (tag t) ↔ t = .char '\'' ∨ t = .char ':' := by
  cases t with
  | char c =>
    have all : ∀ b : UInt8, b ≠ 0 → (delimiter b ↔
        Token.char (Char.ofNat b.toNat) = .char '\'' ∨ Token.char (Char.ofNat b.toNat) = .char ':') :=
      by decide +kernel
    have test := all c.toNat.toUInt8 (tag_ok ok).1
    rw [char_code ok] at test
    exact test
  | keyword k => cases k <;> decide +kernel
  | numeric v => cases v <;> simp [delimiter,tag,tokenBytes,Spec.Value.kind]
  | _ => decide

theorem empty_iff (ok : CodeOK xs) :
    (splitArgs (Spec.spaces (unpack xs))).1 = [] ↔
      delimiter ((afterSpaces (xs.flatMap tokenBytes)).headD 0) := by
  induction xs with
  | nil => exact iff_of_true rfl (.inl rfl)
  | cons t xs ih =>
    by_cases space : t = .char ' '
    · subst t; exact ih ok.tail
    have ne := mt (tag_ok ok).2.2.mp space
    have byte : afterSpaces ((t::xs).flatMap tokenBytes) = (t::xs).flatMap tokenBytes := by
      have n : ((t::xs).flatMap tokenBytes).headD 0 ≠ 32 := by rw [first_token]; exact ne
      unfold afterSpaces
      cases eq : (t::xs).flatMap tokenBytes with
      | nil => rfl
      | cons a as =>
        rw [eq,List.headD_cons] at n
        simp [n]
    obtain ⟨a,as,h,_,blank,colon,quote⟩ := expanded_head ok
    change (splitArgs (Spec.spaces (unpackToken t ++ unpack xs))).1 = [] ↔ _
    rw [byte, first_token, delimiter_tag ok, h, List.cons_append, Spec.spaces, List.dropWhile_cons,
      ite_eq_right (by simpa using mt blank.mp space), ← quote, ← colon]
    rw [splitArgs,Spec.Parser.splitStatement.split]
    by_cases c : a = .char ':'
    · subst a; simp
    by_cases q : a = .char '\''
    · subst a; simp
    simp [q,c]

inductive Exit where
  | finish | system | stop | new
  deriving DecidableEq, Repr

namespace Exit

def keyword : Exit → Keyword
  | .finish => .finish
  | .system => .system
  | .stop => .stop
  | .new => .new

def entry : Exit → Handler
  | .finish => .finish
  | .system => .system
  | .stop => .stop
  | .new => .new

theorem tag_matches (k : Exit) (ok : CodeOK (t::xs)) (known : Valid (t::xs))
    (h : handler ((t :: xs).flatMap tokenBytes) = k.entry) : t = .keyword k.keyword := by
  simp only [handler,first_token] at h
  cases t with
  | char c =>
    have no : ∀ b : UInt8, (b.toNat ≤ 126 ∨ marker b) →
        (if b = 0 ∨ b = 39 then Handler.endLine else route b) ≠ k.entry := by
      cases k <;> decide +kernel
    have eq := Interactive.Entry.Store.Extended.printable_byte (ok c (by simp))
    exact False.elim (no _ ((known c (by simp)).imp_left (by rw [eq]; exact id)) h)
  | keyword key => cases k <;> cases key <;> first | rfl | contradiction
  | numeric v => cases k <;> cases v <;> contradiction
  | _ => cases k <;> contradiction

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

theorem starts (k : Exit) (cmd : Direct w env packed) (h : handler (body cmd.row) = k.entry) :
    ∃ xs, normalized cmd.row = .keyword k.keyword :: xs ∧ CodeOK xs := by
  have ok := cmd.normal
  have known := cmd.known
  rw [physical cmd.ok] at h
  cases eq : normalized cmd.row with
  | nil => rw [eq] at h; cases k <;> contradiction
  | cons t xs =>
    rw [eq] at h ok known
    rw [tag_matches k ok known h]
    exact ⟨_,rfl,ok.tail⟩

def result (w : Spec.Workspace) (env : Runtime) : Exit → Cycle Spec.Session.Context
  | .finish => env.prompt w
  | .stop => Spec.Session.lift env (Spec.report .terminal (env.state w (.input [])) none .stopped)
  | .system => .pure (.done (.ok ()))
  | .new => env.clear.prompt {}

def rejected (w : Spec.Workspace) (env : Runtime) : Cycle Spec.Session.Context :=
  Spec.Session.lift env (Spec.report .terminal (env.state w (.input [])) none .syntaxError)

theorem specification (k : Exit) (cmd : Direct w env packed)
    (start : normalized cmd.row = .keyword k.keyword :: xs) (ok : CodeOK xs) :
    cmd.spec = if delimiter ((afterSpaces (xs.flatMap tokenBytes)).headD 0) then
      k.result w env else rejected w env := by
  have src := semantic cmd.ok
  rw [start] at src
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword k.keyword :: unpack xs at src
  have parsed := parse_command src (by cases k <;> decide)
  by_cases empty : (splitArgs (Spec.spaces (unpack xs))).1 = []
  · rw [ite_eq_left ((empty_iff ok).mp empty)]
    rw [empty] at parsed
    cases k <;> rw [Direct.spec,Spec.Session.dispatch] <;> dsimp only <;> rw [src]
    all_goals
      have valid : Spec.parseStatement cmd.row.source.body = .ok (_,_) := parsed
      simp only [keyword,Spec.Parser.splitStatement, Spec.Parser.splitStatement.split, Spec.execute,
        valid] <;> rfl
  · rw [ite_eq_right (mt (empty_iff ok).mpr empty)]
    have bad : Spec.parseStatement cmd.row.source.body = .error .syntaxError := by
      rw [parsed]
      cases k <;> simp [keyword,Spec.Parser.command,Spec.Parser.standalone,empty,
        Interactive.Entry.Flow.parsed]
    cases k <;> rw [Direct.spec,Spec.Session.dispatch] <;> dsimp only <;> rw [src]
    all_goals
      simp only [keyword,Spec.Parser.splitStatement,Spec.Parser.splitStatement.split,Spec.execute,
        bad] <;> rfl

end Exit
end GWBasic.Proofs.Text.Statement
