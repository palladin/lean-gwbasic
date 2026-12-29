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

structure Counter where
  name : Variable
  bound : Value
  stride : Value
  resume : Cursor
  exit : Cursor
  deriving Repr, DecidableEq

inductive Frame where
  | sub (resume : Cursor)
  | loop (counter : Counter)
  deriving Repr, DecidableEq

structure Request where
  prompt : String
  names : List Variable
  resume : Cursor
  deriving Repr, DecidableEq

inductive Pending where
  | input (prefill : List UInt8)
  | submit (line : List UInt8)
  | answer (request : Request)
  | statement (cursor : Cursor)
  | listing (origin : Option Nat) (lines : List Line)
  | interrupted (origin : Option Nat)
  deriving Repr, DecidableEq

structure State where
  work : Workspace := {}
  column : Nat := 0
  stack : List Frame := []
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

def expression (vars : Values) (tokens : Code) : Evaluation (Value × Code) :=
  match Parser.expression tokens with
  | .error d => .error d
  | .ok (e, rest) => (e.eval vars).bind fun v => .ok (v, rest)

def single (vars : Values) (tokens : Code) : Evaluation Value :=
  match Parser.singleExpression tokens with
  | .error d => .error d
  | .ok e => e.eval vars

/-- Deliver warnings in order and pass the resulting column to the continuation.
Fatal errors end the statement at its original line. -/
def evaluate (device : Device) (s : State) (loc : Option Nat) (r : Evaluation α)
    (finish : State → α → Response) : Response :=
  r.deliver s.column fun col result =>
    let s := { s with column := col }
    match result with
    | .error d => report device s loc d
    | .ok value => finish s value

def variable? : Code → Option (Variable × Code)
  | .char c :: rest => if c.isAlpha then some (Parser.variableName c rest) else none
  | _ => none

def store (s : State) (name : Variable) (value : Value) : State :=
  { s with work.vars := s.work.vars.write name value }

/-- Quoted strings, comments and DATA fields contain no keyword tokens.
A nested IF consumes its own ELSE first. -/
def alternative : Nat → Code → Code
  | _, [] => []
  | n, .keyword .branch :: tail => alternative (n+1) tail
  | 0, .keyword .otherwise :: tail => spaces tail
  | n+1, .keyword .otherwise :: tail => alternative n tail
  | n, _ :: tail => alternative n tail

/-- BASIC tests the numeric value. MBF encodes zero with exponent zero,
regardless of the remaining significand bits. -/
def Value.isZero : Value → Bool
  | .integer n => n.toInt == 0
  | v => (MBF.magnitude v).m == 0

def takeArm (device : Device) (s : State) (pos : Cursor) (arm : Code) :=
  match lineNumber arm with
  | some (target, _) => jump device s pos target
  | none => advance device s { pos with body := Parser.skipSeparators arm }

def chooseArm (device : Device) (s : State) (pos : Cursor) (value : Value) (tail : Code) :=
  let selected := match tail with
    | .keyword .thenDo :: xs => some (spaces xs)
    | .keyword .goTo :: _ => some tail
    | _ => none
  match selected with
  | none => report device s pos.line .syntaxError
  | some arm => takeArm device s pos (if value.isZero then alternative 0 arm else arm)

def branch (device : Device) (s : State) (pos : Cursor) (args : Code) :=
  -- Split the condition as an expression, keeping the complete tail for ELSE.
  let (body, _) := Parser.splitStatement.split false false args
  evaluate device s pos.line (expression s.work.vars body) fun s (value, rest) =>
    chooseArm device s pos value (args.drop (body.length - rest.length))

def frameLimit := 10

def goSub (device : Device) (s : State) (next : Cursor) (args : Code) : Response :=
  match lineNumber args with
  | none => report device s next.line .syntaxError
  | some (target, _) =>
    if s.stack.length ≥ frameLimit then report device s next.line .memory
    else jump device { s with stack := .sub next :: s.stack } next target

def returnSub (device : Device) (s : State) (next : Cursor) (args : Code) : Response :=
  match s.stack.dropWhile (fun f => match f with | .loop _ => true | _ => false) with
  | .sub resume :: stack =>
    let s := { s with stack }
    if args.isEmpty then advance device s resume else
    match lineNumber args with
    | some (target, _) => jump device s next target
    | none => report device s next.line .syntaxError
  | _ => report device s next.line .returnWithoutGoSub

end GWBasic.Spec
