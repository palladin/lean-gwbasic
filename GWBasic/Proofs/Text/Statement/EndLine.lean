import GWBasic.Proofs.Text.Statement.Decode
import GWBasic.Proofs.Text.Control.Prompt
import GWBasic.Proofs.Interactive.Control.Split

/-! Empty direct lines, REM, apostrophe comments and a skipped ELSE
arm all follow endLine to the prompt without a break request. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (Context located Frame compared splitGas)
open Interactive.Entry.Store.Extended (CodeOK tag)
open Spec (Code Token)
open Spec.Parser (skipSeparators)
open Kraken.AArch64 (MachineState)

verify_text L.endLine .. L.endLine_4

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

theorem end_line {s m gas} (saved : Saved w env packed s m)
    (work : Work w env packed s) (here : Reader.Result s m textpc%L.endLine s m)
    (enough : 40 ≤ gas) :
    Returned (env.prompt w) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,cmp,atTest,first⟩ := Block.single here.rep
    (by change (textpc%L.endLine : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.endLine s)
  have cond : (compared s .X24 0).equal = true := by simp [compared,work.direct]
  have step := textstep%L.endLine_4 (compared s .X24 0)
  rw [cond,ite_eq_left rfl] at step
  obtain ⟨b,branch,atOk,last⟩ := Block.single atTest
    (by change (textpc%L.endLine_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel) step
  have ready := (Control.Live.direct saved work here).move
    (Frame.refl.cmp (r:=.X24) (v:=0) (rs:=[])) atOk (first.trans last)
  have path : Console.cycle .terminal (k+2) (.running none m) = Console.cycle .terminal k (.running none b) := by
    rw [Block.physical_eq,Block.physical_eq,Block.physical,advance,cmp]
    dsimp only
    rw [advance,branch]; rfl
  rw [path]
  exact Control.promptAt env ready work.column (by change s.get .X24 ≠ 2#64;rw [work.direct];decide) (by omega)

def isEnd (t : Token) :=
  t = .char '\'' ∨ t = .keyword .rem ∨ t = .keyword .otherwise

theorem end_tag {t : Token} {xs : Code} (ok : CodeOK (t::xs)) (known : Valid (t::xs))
    (endline : handler ((t :: xs).flatMap tokenBytes) = .endLine) : isEnd t := by
  simp only [handler,first_token] at endline
  cases t with
  | char c =>
    have lemma' : ∀ b : UInt8, (b.toNat ≤ 126 ∨ marker b) → b ≠ 0 →
        (if b = 0 ∨ b = 39 then Handler.endLine else route b) = .endLine → b = 39 := by decide +kernel
    have allowed := known c (by simp)
    have nz := (Interactive.Entry.Store.Extended.tag_ok ok).1
    have eq := Interactive.Entry.Store.Extended.printable_byte (ok c (by simp))
    have tag' := lemma' c.toNat.toUInt8 (allowed.imp_left (by rw [eq]; exact id)) nz endline
    have cc := char_code ok
    rw [tag'] at cc
    exact .inl (congrArg Token.char cc.symm)
  | keyword k =>
    cases k <;> first | exact .inr (.inl rfl) | exact .inr (.inr rfl) | contradiction
  | numeric v => cases v <;> contradiction
  | _ => contradiction

theorem Direct.normal {cmd : Direct w env packed} : CodeOK (normalized cmd.row) :=
  cmd.ok.sub (List.dropWhile_subset _)

theorem Direct.known {cmd : Direct w env packed} : Valid (normalized cmd.row) :=
  ((valid cmd.row.origin).sub cmd.row.suffix.subset).sub (List.dropWhile_subset _)

theorem end_spec {r : Fragment} {w : Spec.Workspace} {env : Runtime}
    (ok' : CodeOK r.encoded.body) (h : handler (body r) = .endLine)
    (pending : Spec.Pending) (loc : Option Nat) (lines : List Spec.Line) :
    Spec.Session.dispatch .terminal env (env.state w pending) ⟨loc,r.source.body,lines⟩ =
      Spec.Session.lift env (Spec.beginLine .terminal (env.state w pending) lines) := by
  have parsed := semantic ok'
  have ok : CodeOK (normalized r) := ok'.sub (List.dropWhile_subset _)
  have known : Valid (normalized r) :=
    ((valid r.origin).sub r.suffix.subset).sub (List.dropWhile_subset _)
  rw [physical ok'] at h
  cases eq : normalized r with
  | nil =>
    rw [eq] at parsed
    change skipSeparators r.source.body = [] at parsed
    rw [Spec.Session.dispatch]
    dsimp only
    rw [parsed]
    change Spec.Session.lift env (Spec.execute .terminal (env.state w pending)
      ⟨loc,r.source.body,lines⟩) = _
    rw [Spec.execute, Spec.parseStatement]
    dsimp only
    rw [parsed]; rfl
  | cons t xs =>
    rw [eq] at parsed ok known h
    rcases end_tag ok known h with rfl | rfl | rfl
    all_goals
      change skipSeparators r.source.body = _ :: Record.unpack xs at parsed
      rw [ Spec.Session.dispatch]
      dsimp only
      rw [parsed]
      change Spec.Session.lift env (Spec.execute .terminal (env.state w pending)
        ⟨loc,r.source.body,lines⟩) = _
      rw [Spec.execute,Spec.parseStatement]
      dsimp only
      rw [parsed]
      rfl

theorem endLine_correct (cmd : Direct w env packed) (h : handler (body cmd.row) = .endLine) :
    Returned cmd.spec cmd.run := by
  rw [show cmd.spec = env.prompt w from end_spec cmd.ok h cmd.pending none []]
  have ready := cmd.here
  rw [h] at ready
  exact end_line cmd.saved cmd.work ready (Nat.le_trans (by decide : 40 ≤ reserve) cmd.enough)

end GWBasic.Proofs.Text.Statement
