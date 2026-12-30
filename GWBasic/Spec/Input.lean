import GWBasic.Spec.Control

namespace GWBasic.Spec

open Core (Device)

def targets (tokens : Code) :=
  loop tokens.length tokens
where
  loop : Nat → Code → Option (List Variable)
    | 0, _ => none
    | n+1, args => do
      let (name, rest) ← variable? args
      match rest with
      | [] => return [name]
      | .char ',' :: tail => return name :: (← loop n (spaces tail))
      | _ => none

def inputRequest (args : Code) (resume : Cursor) : Option Request := do
  let (prompt, rest) ← match args with
    | .char '"' :: tail =>
      let text := tail.takeWhile (· != .char '"')
      let .char '"' :: after := tail.drop text.length | none
      match spaces after with
      | .char ';' :: more => some (expand text ++ "? ", spaces more)
      | .char ',' :: more => some (expand text, spaces more)
      | _ => none
    | _ => some ("? ", args)
  return ⟨prompt, ← targets rest, resume⟩

def ask (s : State) (request : Request) : Response :=
  emit request.prompt (.pure (.next { s with column := 0, pending := .answer request }))

/-- INPUT accepts signed literals and blank fields. It never evaluates
a BASIC expression supplied as an answer. -/
def field (tokens : Code) : Option (Value × Code) := do
  let (sign, rest) := match spaces tokens with
    | .char '-' :: tail => (some true, spaces tail)
    | .char '+' :: tail => (some false, spaces tail)
    | rest => (none, rest)
  if sign.isSome && (rest.head? == some .hex || rest.head? == some .octal) then none else
  match rest with
  | [] | .char ',' :: _ => some (.integer 0, rest)
  | .numeric _ :: _ | .hex :: _ | .octal :: _ | .char '.' :: _ =>
    let .ok (.literal value, tail) := Parser.primary rest | none
    return (if sign.getD false then value.negate else value, tail)
  | _ => none

def fields : List Variable → Code → Option (List (Variable × Value))
  | [], _ => none
  | name :: names, tokens => do
    let (value, rest) ← field tokens
    if names.isEmpty then
      guard rest.isEmpty
      return [(name, value)]
    let .char ',' :: tail := rest | none
    return (name, value) :: (← fields names tail)

/-- Console input ignores spaces and repeated decimal points. A type
suffix ! or # ends the field's digits. A percent sign is invalid. -/
def normalize : List Char → Option (List Char) :=
  loop false false
where
  loop (point done : Bool) : List Char → Option (List Char)
    | [] => some []
    | ',' :: rest => (loop false false rest).map (',' :: ·)
    | c :: rest =>
      if done || c == ' ' || (point && c == '.') then loop point done rest
      else if c == '%' then none
      else (loop (point || c == '.') (c == '!' || c == '#') rest).map (c :: ·)

/-- A range error during assignment leaves earlier, successfully
assigned fields intact. -/
def receive.commit (device : Device) (request : Request) (st : State) : List (Variable × Value) → Response
  | [] => advance device st request.resume
  | (name, value) :: rest =>
    evaluate device st request.resume.line (value.coerceTo name.kind) fun st v =>
      receive.commit device request (store st name v) rest

/-- Scan the whole answer with the session's reserved words. A keyword
can end line-number mode even in an invalid answer, changing which
numeric literals issue warnings before the retry. -/
def receiveWith (reserved : List String) (device : Device) (s : State) (request : Request)
    (bytes : List UInt8) : Response :=
  let s := { s with column := 0 }
  let retry := emit "?Redo from start\r\n" (ask s request)
  match normalize (bytes.map (Char.ofNat ·.toNat)) with
  | none => retry
  | some chars =>
    let (tokens, warnings) := Tokenizer.scanLine chars reserved
    let result := match fields request.names tokens with
      | none => retry
      | some pairs => receive.commit device request s pairs
    Nat.repeat (emit "Overflow\r\n") warnings result

def receive (device : Device) (s : State) (request : Request) (bytes : List UInt8) : Response :=
  receiveWith [] device s request bytes

end GWBasic.Spec
