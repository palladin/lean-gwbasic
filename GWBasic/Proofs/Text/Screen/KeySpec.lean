import GWBasic.Proofs.Text.Screen.Mode

/-! KEY's effects occur before the test for trailing junk. A failure
of that last test therefore reports an error in the new environment. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive
open Interactive.Entry.Flow (splitArgs split_spaces)
open Statement (Fragment normalized body Command)
open Control (Tail Tokens)
open Spec (Code spaces)
open Record (unpack)

variable {w : Spec.Workspace} {env : Runtime} {loc : Option Nat} {onBar : Bool} {r : Fragment}
  {xs ys : Code}

def keyAction (cmd : Command w env) (xs : Code) :=
  Spec.Session.perform .terminal (env.state w cmd.pending) cmd.loc env
    (Spec.Text.key (splitArgs (unpack xs)).1)
    (fun e st _ => Spec.Session.lift e (Spec.advance .terminal st
      ⟨cmd.loc,(splitArgs (unpack xs)).2,cmd.following⟩))

theorem keySpec (cmd : Command w env) (start : normalized cmd.row = mark 150 :: xs)
    (a : Tokens xs) : cmd.spec = keyAction cmd (spaces xs) := by
  obtain ⟨parsed, name, trim⟩ := cmd.readName "KEY" start a
  simp only [Command.spec, Spec.Session.dispatch, parsed, name, trim]
  rfl

theorem trimAgain (a : Tokens xs) :
    spaces (splitArgs (unpack (spaces xs))).1 = (splitArgs (unpack (spaces xs))).1 := by
  rw [←a.source,split_spaces]
  apply List.dropWhile_beq_eq_self_of_head?_ne
  intro first
  obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp first
  exact Entry.Flow.space_free _ tail eq

theorem invalid (cmd : Command w env) (trim : spaces (splitArgs (unpack xs)).1 = (splitArgs (unpack xs)).1)
    (off : (named xs).1 ≠ "OFF") (on' : (named xs).1 ≠ "ON") :
    keyAction cmd xs = cmd.error .syntaxError := by
  rw [keyAction,Spec.Text.key,trim]
  unfold named at off on'
  simp only [beq_eq_false_iff_ne.mpr off,beq_eq_false_iff_ne.mpr on']
  rfl

def nextKey (cmd : Command w env) (onBar : Bool) (xs : Code) :=
  let e := {env with keyBar := onBar}
  let st := env.reset.state w cmd.pending
  Spec.Session.lift e (if (splitArgs (unpack xs)).1 = [] then
    Spec.advance .terminal st ⟨cmd.loc,(splitArgs (unpack xs)).2,cmd.following⟩
    else Spec.report .terminal st cmd.loc .syntaxError)

def keyEffect (onBar : Bool) (rest : Cycle Spec.Session.Context) :=
  if onBar then clear rest else output "\x1b[r\x1b[2J\x1b[H".toUTF8.data.toList rest

theorem enabled (cmd : Command w env) (align : Aligned (mark (modeByte onBar) :: ys))
    (trim : spaces (splitArgs (unpack (mark (modeByte onBar) :: ys))).1 =
      (splitArgs (unpack (mark (modeByte onBar) :: ys))).1) (a : Tokens ys) :
    keyAction cmd (mark (modeByte onBar) :: ys) = keyEffect onBar (nextKey cmd onBar (spaces ys)) := by
  have mode := readMode align
  unfold named at mode
  have next : (splitArgs (unpack (mark (modeByte onBar) :: ys))).2 =
      (splitArgs (unpack ys)).2 := by cases onBar <;> rfl
  rw [keyAction,Spec.Text.key,trim,mode,next,nextKey,←a.source,split_spaces]
  dsimp only
  cases h : spaces (splitArgs (unpack ys)).1 <;> cases onBar <;> rfl

theorem keyTail {r : Fragment} (ok : Interactive.Entry.Store.Extended.CodeOK r.encoded.body)
    (start : normalized r = mark 150 :: xs) : Tail r (spaces xs) := by
  have h := Tail.start ok
  rw [start] at h
  exact h.afterMarker.spaced

theorem modeTail (h : Tail r (mark (modeByte onBar) :: ys)) : Tail r (spaces ys) :=
  (h.afterMarker (by cases onBar <;> rfl)).spaced

end GWBasic.Proofs.Text.Screen
