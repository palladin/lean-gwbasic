import GWBasic.Proofs.Text.Screen.Mode
import GWBasic.Proofs.Text.Control.Tail

/-! KEY's effects occur before the test for trailing junk. A failure
of that last test therefore reports an error in the new environment. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

def keyAction (cmd : Command w env) (xs : Code) :=
  Spec.Session.perform .terminal (env.state w cmd.pending) cmd.loc env
    (Spec.Text.key (splitArgs (unpack xs)).1)
    (fun e st _ => Spec.Session.lift e (Spec.advance .terminal st
      ⟨cmd.loc,(splitArgs (unpack xs)).2,cmd.following⟩))

theorem keySpec (cmd : Command w env) (start : normalized cmd.row = mark 150 :: xs)
    (a : Tokens xs) : cmd.spec = keyAction cmd (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "KEY" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "KEY".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "KEY" ++ unpack xs) =
      (Statement.spelling "KEY" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,keyAction,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "KEY" ++ (splitArgs (unpack xs)).1) =
    ("KEY",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem trimAgain (a : Tokens xs) :
    spaces (splitArgs (unpack (spaces xs))).1 = (splitArgs (unpack (spaces xs))).1 := by
  rw [←a.source,split_spaces]
  dsimp only
  have free := List.head?_dropWhile_not (fun x : Token => x == .char ' ') (splitArgs (unpack xs)).1
  unfold spaces
  generalize List.dropWhile _ _ = ys at *
  cases ys with
  | nil => rfl
  | cons y ys =>
    exact List.dropWhile_cons_of_neg (by simpa using free)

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
  have shape : Shape .code (.char 'K' :: .char 'E' :: .char 'Y' :: unpack xs) := h.shape
  exact (h.drop shape.step.step.step).spaced

theorem modeTail (h : Tail r (mark (modeByte onBar) :: ys)) : Tail r (spaces ys) := by
  apply Tail.spaced
  apply h.drop
  cases onBar with
  | false =>
    have shape : Shape .code (.char 'O' :: .char 'F' :: .char 'F' :: unpack ys) := h.shape
    exact shape.step.step.step
  | true =>
    have shape : Shape .code (.char 'O' :: .char 'N' :: unpack ys) := h.shape
    exact shape.step.step

end GWBasic.Proofs.Text.Screen
