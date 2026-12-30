import GWBasic.Proofs.Text.Files.Spelling

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-! Expose the continuation after each part of the high-level parser.
The decomposition is definitional, including the boundary check. -/

def acceptOption (after : List Char) (accepted : Command) :=
  match blanks after with
  | a :: more =>
    if a.toUpper != 'A' || !(blanks more).isEmpty then Command.syntax else accepted
  | _ => Command.syntax

def checkTail (word : String) (tail : List Char) (accepted : Command) :=
  if !tail.isEmpty then
    if word != "SAVE" then Command.syntax
    else match tail with
      | ',' :: more => acceptOption more accepted
      | _ => .syntax
  else accepted

def request (word : String) (chars : List Char) :=
  let name := chars.takeWhile (· != '"')
  let tail := blanks (chars.drop (name.length + 1))
  checkTail word tail (if name.isEmpty then .badName
    else if word == "LOAD" then .load (String.ofList name) else .save (String.ofList name))

def argumentText (word : String) (rest : List Char) : Command :=
  match blanks rest with
  | [] => .missing
  | '"' :: chars => request word chars
  | _ => .syntax

def remainder (word : String) (rest : List Char) : Command :=
  match rest with
  | [] => .missing
  | ' ' :: _ | '"' :: _ => argumentText word rest
  | _ => .ordinary

def dispatch (xs : List UInt8) : Command :=
  let word := wordAt xs
  if word != "LOAD" && word != "SAVE" then .ordinary
  else remainder word ((xs.map char).drop 4)

theorem parser_eq (xs) : Spec.Files.parse xs = dispatch (skip xs) := by
  let classify := fun (input : List Char) =>
    let word := (String.ofList (input.take 4)).toUpper
    if word != "LOAD" && word != "SAVE" then Command.ordinary
    else remainder word (input.drop 4)
  change classify (blanks (xs.map char)) = classify ((skip xs).map char)
  rw [map_blanks]

def verbString (v : UInt8) := if v = 1 then "LOAD" else "SAVE"

theorem accept_eq (ys : List UInt8) (cmd : Command) :
    acceptOption (ys.map char) cmd = if ascii ys then cmd else .syntax := by
  rw [acceptOption,map_blanks,ascii]
  cases skip ys with
  | nil => rfl
  | cons a xs =>
    simp only [List.map_cons,map_blanks,List.isEmpty_map]
    by_cases h : lower a = 97
    · simp [letterA,h]
    · simp [letterA,h]

private theorem comma_eq (y : UInt8) (ys : List Char) (cmd : Command) :
    (match char y :: ys with
     | ',' :: more => acceptOption more cmd
     | _ => Command.syntax) = if y = 44 then acceptOption ys cmd else .syntax := by
  split
  · next more h =>
      have e := List.cons.inj h
      rw [ite_eq_left ((comma_byte _).mp e.1),e.2]
  · next h =>
      have no : y ≠ 44 := by
        intro eq
        subst y
        exact h ys rfl
      rw [ite_eq_right no]

theorem check_eq (op : Valid verb) (xs : List UInt8) (cmd : Command) :
    checkTail (verbString verb) (blanks (xs.map char)) cmd =
      if validTail verb xs then cmd else .syntax := by
  unfold checkTail
  rw [map_blanks,validTail]
  cases skip xs with
  | nil => rfl
  | cons a ys =>
    rcases op with rfl | rfl
    · simp [verbString]
    · simp only [List.map_cons,List.isEmpty_cons,Bool.not_false,↓reduceIte]
      change (if ("SAVE" != "SAVE") then Command.syntax else _) = _
      rw [ite_eq_right (by decide : ¬("SAVE" != "SAVE") = true),comma_eq,accept_eq]
      by_cases good : a = 44 <;> simp [good]

theorem request_eq (op : Valid verb) (ys : List UInt8) :
    request (verbString verb) (ys.map char) = quoted verb ys := by
  simp only [request,map_name,List.length_map,← List.map_drop,check_eq op,quoted,tailBytes,
    named,spelling,List.isEmpty_map]
  rcases op with rfl | rfl <;> rfl

end GWBasic.Proofs.Text.Files.Parser
