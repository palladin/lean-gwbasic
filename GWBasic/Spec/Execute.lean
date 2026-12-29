import GWBasic.Spec.Input
import GWBasic.Spec.Loops

/-! A direct command and a stored statement have the same continuation.
Only the device decides whether completion returns to the prompt. -/

namespace GWBasic.Spec

open GWBasic.Core

/-- The cursor already points past this statement. Fall through with
advance, jump to a different line, or return to the prompt. -/
def executeStatement (device : Device) (s : State) (next : Cursor) : Statement → Response
  | .assign name expr =>
    let assignment := (expr.eval s.work.vars).bind (assign s.work.vars name)
    evaluate device s next.line assignment fun s vars =>
      advance device { s with work.vars := vars } next
  | .print items =>
    printItems device s.work.vars s.column items fun column error =>
      match error with
      | none => advance device { s with column } next
      | some d => report device { s with column } next.line d
  | .goTo target => jump device s next target
  | .runExpression arg =>
    evaluate device s next.line (arg.eval s.work.vars) fun s _ =>
      report device s next.line .typeMismatch
  | .run start =>
    let fresh := { s with work.vars := [], stack := [] }
    match start with
    | none => beginLine device fresh s.work.lines
    | some target => jump device fresh next target
  | .list range => listLines device s next.line (s.work.range range)
  | .edit ref => editLine device s next.line ref
  | .cls mode =>
    let arg := mode.elim (Evaluation.ok (.integer 0)) (fun expr => expr.eval s.work.vars)
    evaluate device s next.line arg fun s value => clearScreen device s next value
  | .new => prompt device { s with work := {} }
  | .finish => prompt device s
  | .stop => report device s next.line .stopped
  | .system => close
  | .input args =>
    match inputRequest args next with
    | none => report device s next.line .syntaxError
    | some request => ask s request
  | .forLoop args => startLoop device s next args
  | .nextLoop args => iterate device s { next with body := args }
  | .branch args => branch device s next args
  | .otherwise => beginLine device s next.following
  | .goSub args => goSub device s next args
  | .returnSub args => returnSub device s next args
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
  | .answer request => ask s request
  | .interrupted origin => report device s origin .stopped
  | .statement pos => execute device s pos
  | .listing _ [] => prompt device s
  | .listing loc (line :: rest) =>
    let next := { s with column := 0, work.current := line.number }
    emit (line.text ++ "\r\n") (listLines device next loc rest)
  | .submit bytes => processInput device s (parseInput bytes)

end GWBasic.Spec
