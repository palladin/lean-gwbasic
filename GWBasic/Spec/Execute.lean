import GWBasic.Spec.Parser
import GWBasic.Spec.Print
import GWBasic.Spec.Store

/-! Small-step semantics of direct commands and stored BASIC statements.
A cursor holds the remaining statements and numbered lines. Every
transfer to a statement yields to the enclosing fuelled session. -/

namespace GWBasic.Spec

open GWBasic.Core

structure Cursor where
  line : Option Nat
  body : Code
  following : List Line
  deriving Repr, DecidableEq

inductive Pending where
  | input (prefill : List UInt8)
  | submit (line : List UInt8)
  | statement (cursor : Cursor)
  | listing (origin : Option Nat) (lines : List Line)
  | interrupted (origin : Option Nat)
  deriving Repr, DecidableEq

structure State where
  work : Workspace := {}
  column : Nat := 0
  pending : Pending := .input []
  deriving Repr, DecidableEq

def submit (s : State) (line : List UInt8) : State :=
  { work := s.work, pending := .submit line }

abbrev Response := Cycle State

def accept (w : Workspace) (prefill : List UInt8 := []) : Response :=
  .pure (.next { work := w, pending := .input prefill })

def close : Response := .pure (.done (.ok ()))

def prompt (device : Device) (s : State) : Response :=
  startLine s.column (match device with
    | .terminal => emit "Ok\r\n" (accept s.work)
    | .file => close)

def prefill (w : Workspace) (line : Line) : Response :=
  let bytes := line.text.toUTF8.data.toList.take capacity
  output bytes (accept { w with current := line.number } bytes)

def report (device : Device) (s : State) (loc : Option Nat) (d : Diagnostic) : Response :=
  let whereAt := loc.elim "" (fun n => " in " ++ toString n)
  let after := match device with
    | .file => close
    | .terminal =>
      let correction : Option Line := do
        guard (d == Diagnostic.syntaxError)
        let n ← loc
        (← s.work.target n).head?
      emit "Ok\r\n" (correction.elim (accept s.work) (prefill s.work))
  startLine s.column <| notice device .diagnostic <| emit (d.text ++ whereAt ++ "\r\n") after

/-- A break reply takes effect at the next cycle, in place of the
pending statement or LIST row. A silent GOTO still consumes a step. -/
def poll (s : State) (origin : Option Nat) (next : Pending) : Response :=
  .impure .checkBreak fun stop =>
    .pure (.next { s with pending := if stop then .interrupted origin else next })

def beginLine (device : Device) (s : State) : List Line → Response
  | [] => prompt device s
  | line :: rest =>
    poll s (some line.number) (.statement ⟨some line.number, line.body, rest⟩)

def advance (device : Device) (s : State) (next : Cursor) : Response :=
  if next.body.isEmpty then beginLine device s next.following
  else poll s next.line (.statement next)

def jump (device : Device) (s : State) (pos : Cursor) (target : Nat) : Response :=
  match s.work.target target with
  | none => report device s pos.line .undefinedLine
  | some lines => beginLine device s lines

def listLines (device : Device) (s : State) (loc : Option Nat)
    (lines : List Line) : Response :=
  match lines with
  | [] => prompt device s
  | _ =>
    match device with
    | .terminal => poll s loc (.listing loc lines)
    | .file => emit (String.join (lines.map fun l => l.text ++ "\r\n")) close

def editLine (device : Device) (s : State) (origin : Option Nat) (ref : LineRef) : Response :=
  let n := s.work.resolve ref
  let work := { s.work with current := n }
  match (work.target n).bind List.head? with
  | none => report device { s with work } origin .undefinedLine
  | some line => startLine s.column (if device == .file then close else prefill work line)

def clearScreen (device : Device) (s : State) (next : Cursor) (mode : Value) : Response :=
  match mode.convert .integer with
  | some (.integer n) =>
    if n < 0 || n > 2 then report device s next.line .illegal
    else if n == 1 then advance device s next
    else clear (advance device { s with column := 0 } next)
  | _ => report device s next.line .overflow

/-- The cursor already points past this statement. Fall through with
advance, jump to a different line, or return to the prompt. -/
def executeStatement (device : Device) (s : State) (next : Cursor) : Statement → Response
  | .assign name expr =>
    let assignment := (expr.eval s.work.vars).bind (assign s.work.vars name)
    assignment.deliver s.column fun column result =>
    let s := { s with column }
    match result with
    | .error d => report device s next.line d
    | .ok vars => advance device { s with work.vars := vars } next
  | .print items =>
    printItems device s.work.vars s.column items fun column error =>
      match error with
      | none => advance device { s with column } next
      | some d => report device { s with column } next.line d
  | .goTo target => jump device s next target
  | .runExpression arg =>
    (arg.eval s.work.vars).deliver s.column fun column result =>
    let d := match result with
      | .ok _ => Diagnostic.typeMismatch
      | .error d => d
    report device { s with column } next.line d
  | .run start =>
    let fresh := { s with work.vars := [] }
    match start with
    | none => beginLine device fresh s.work.lines
    | some target => jump device fresh next target
  | .list range => listLines device s next.line (s.work.range range)
  | .edit ref => editLine device s next.line ref
  | .cls mode =>
    let arg := mode.elim (Evaluation.ok (.integer 0)) (fun expr => expr.eval s.work.vars)
    arg.deliver s.column fun column result =>
    let s := { s with column }
    match result with
    | .error d => report device s next.line d
    | .ok value => clearScreen device s next value
  | .new => prompt device { s with work := {} }
  | .finish => prompt device s
  | .stop => report device s next.line .stopped
  | .system => close
  | .skip => advance device s next

/-- Stored lines and direct commands enter the same parser here. -/
def execute (device : Device) (s : State) (pos : Cursor) : Response :=
  match parseStatement pos.body with
  | .error d => report device s pos.line d
  | .ok (statement, rest) => executeStatement device s { pos with body := rest } statement

def processInput (device : Device) (s : State) : Input → Response
  | .overflow rest => emit "Overflow\r\n" (processInput device s rest)
  | .blank => accept s.work
  | .invalid => report device s none .syntaxError
  | .direct body => execute device s ⟨none, body, []⟩
  | .edit line =>
    match s.work.edit line with
    | .error d => report device s none d
    | .ok w => accept w

def step (device : Device) (s : State) : Response :=
  match s.pending with
  | .input line => accept s.work line
  | .interrupted origin => report device s origin .stopped
  | .statement pos => execute device s pos
  | .listing _ [] => prompt device s
  | .listing loc (line :: rest) =>
    let next := { s with column := 0, work.current := line.number }
    emit (line.text ++ "\r\n") (listLines device next loc rest)
  | .submit bytes => processInput device s (parseInput bytes)

end GWBasic.Spec
