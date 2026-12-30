import GWBasic.Spec.Control

namespace GWBasic.Spec

open Core (Device)

structure Header where
  name : Variable
  start : Value
  bound : Value
  stride : Value
  deriving Repr, DecidableEq

/-- All three expressions see the old variables. The converted limit
needs a free frame before STEP is evaluated. The counter is assigned
only after the matching NEXT has been found. -/
def header (s : State) (args : Code) : Evaluation Header := do
  let vars := s.work.vars
  let some (name, .char '=' :: rhs) := variable? args | .error .syntaxError
  let (initial, .keyword .to :: rest) ← expression vars rhs | .error .syntaxError
  let start ← initial.coerceTo name.kind
  if name.kind == .double then return ← .error .typeMismatch
  let (limit, rest) ← expression vars rest
  let bound ← limit.coerceTo name.kind
  if s.stack.length ≥ frameLimit then return ← .error .memory
  let step ← match rest with
    | [] => pure (Value.integer 1)
    | .keyword .stride :: tail => single vars tail
    | _ => Evaluation.error .syntaxError
  let stride ← step.coerceTo name.kind
  return ⟨name, start, bound, stride⟩

/-- In NEXT J,I the comma closes another loop at the same line.
Track only commas in a NEXT list while skipping nested loops. -/
def scanNext (depth : Nat) (tokens : Code) : Sum Nat Code :=
  loop depth false tokens
where
  loop : Nat → Bool → Code → Sum Nat Code
    | n, _, [] => .inl n
    | n, more, x :: rest =>
      if x == .keyword .forLoop then loop (n+1) false rest
      else if x == .keyword .nextLoop || (more && x == .char ',') then
        match n with
        | 0 => .inr (spaces rest)
        | n+1 => loop n true rest
      else
        -- A comma inside literal text cannot close another loop.
        let stop := x == .char ':' || x == .char '"' || x == .char '\'' ||
          x == .keyword .rem || x == .keyword .data
        loop n (more && !stop) rest

def findNext (pos : Cursor) : Option Cursor :=
  search 0 pos.line pos.body pos.following
where
  search (depth : Nat) (line : Option Nat) (body : Code) (lines : List Line) : Option Cursor :=
      match scanNext depth body with
      | .inr args => some ⟨line, args, lines⟩
      | .inl n =>
        match lines with
        | [] => none
        | l :: rest => search n (some l.number) l.body rest

def pastLimit (value bound stride : Value) :=
  if stride.negative then order value bound == .lt else order value bound == .gt

/-- NEXT checks the position as well as an optional name. Increment
in the counter's type before testing the end condition. -/
def iterate (device : Device) (s : State) (pos : Cursor) : Response :=
  loop s.stack pos s
where
  loop (stack : List Frame) (current : Cursor) (st : State) : Response :=
    match stack with
    | [] | .sub _ :: _ => report device st current.line .nextWithoutFor
    | .loop c :: rest =>
      if c.exit.line != current.line || c.exit.body != current.body then loop rest current st else
      let tail := (variable? current.body).map Prod.snd |>.getD current.body
      let add := do
        let v ← applyOp .plus (st.work.vars.read c.name) c.stride
        v.coerceTo c.name.kind
      evaluate device st current.line add fun st value =>
        let st := store st c.name value
        if !pastLimit value c.bound c.stride then advance device { st with stack } c.resume
        else
          let st := { st with stack := rest }
          match tail with
          | .char ',' :: more => loop rest { current with body := spaces more } st
          | [] | .char ':' :: _ | .char '\'' :: _ =>
            advance device st { current with body := Parser.skipSeparators tail }
          | _ => report device st current.line .syntaxError
  termination_by stack.length

/-- Check the matching NEXT before assigning the initial value. Text mode
can also reject a reserved word in the optional counter position. -/
def enterLoop (device : Device) (s : State) (next : Cursor) (h : Header)
    (invalid : Code → Bool := fun _ => false) :=
  match findNext next with
  | none => report device s next.line .forWithoutNext
  | some exit =>
    if invalid exit.body then report device s exit.line .syntaxError else
    let name := (variable? exit.body).map Prod.fst
    if name.any (· != h.name) then report device s exit.line .nextWithoutFor
    else
      let counter : Counter := ⟨h.name, h.bound, h.stride, next, exit⟩
      let s := store { s with stack := .loop counter :: s.stack } h.name h.start
      if pastLimit h.start h.bound h.stride then iterate device s exit
      else advance device s next

def startLoop (device : Device) (s : State) (next : Cursor) (args : Code) :=
  evaluate device s next.line (header s args) fun s h => enterLoop device s next h

end GWBasic.Spec
