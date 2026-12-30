import GWBasic.Spec.Text
import GWBasic.Spec.Batch
import GWBasic.Spec.Files

namespace GWBasic.Spec.Session

open Core Action

/-- A LINE INPUT destination is saved across the same editor cycles as INPUT. -/
structure Context where
  state : State := boot
  env : Environment := {}
  lineInput : Option (Symbol × List Nat × Cursor × Bool) := none

abbrev Transition := Cycle Context

def lift (env : Environment) (x : Response) : Transition :=
  mapNext (fun s => { state := resumeBasic s, env }) x

def sendError (device : Device) (s : Spec.State) (loc : Option Nat)
    (env : Environment) : Error → Transition
  | .closed => .pure (.done (.ok ()))
  | .basic d => lift env (report device s loc d)
  | .message msg =>
    let suffix := loc.elim "" (fun n => " in " ++ toString n)
    lift env (startLine s.column (notice device .diagnostic
      (emit (msg ++ suffix ++ "\r\n") (prompt device {s with column := 0}))))

def perform (device : Device) (s : Spec.State) (loc : Option Nat)
    (env : Environment) (action : Action α) (k : Environment → Spec.State → α → Transition) : Transition :=
  Freer.bind (action.run ⟨s.column, env⟩) fun
    | (.error d, st) => sendError device {s with column := st.column} loc st.env d
    | (.ok v, st) => k st.env {s with column := st.column} v

def assignment (w : Workspace) (args : Code) : Action Workspace := do
  let (name, ix, rest) ← Expression.target w args
  if (name.scalar ix).isNone then discard (resolve w name ix)
  let .char '=' :: rhs := rest | throw (.basic .syntaxError)
  let (v, []) ← Expression.read w rhs | throw (.basic .syntaxError)
  Action.store w name ix v

/-- DEFDBL reads one letter at a time. A reserved word such as LEN
is one token. A longer ordinary name still starts with a letter. -/
def typeLetter (xs : Code) : Option (Char × Code) := do
  let .char a :: rest := xs | none
  guard (a.isAlpha && !textKeywords.contains (identifier xs).1)
  return (a, spaces rest)

def typeRange (xs : Code) : Option (Char × Char × Code) := do
  let (a, rest) ← typeLetter xs
  let .char '-' :: more := rest | return (a, a, rest)
  let (b, tail) ← typeLetter (spaces more)
  guard (a ≤ b)
  return (a, b, tail)

def setDoubles (env : Environment) (a b : Char) : Environment :=
  let letters := List.range' a.toNat (b.toNat + 1 - a.toNat)
  let doubles := letters.foldl (fun ds i =>
    let c := Char.ofNat i
    if ds.contains c then ds else c :: ds) env.doubles
  {env with doubles}

/-- Each complete range takes effect before the next comma is checked. -/
def defineDoubles (xs : Code) : Action Unit := loop xs.length xs
where
  loop : Nat → Code → Action Unit
    | 0, _ => throw (.basic .syntaxError)
    | n+1, rest => do
      let some (a,b,tail) := typeRange (spaces rest) | throw (.basic .syntaxError)
      updateEnv fun e => setDoubles e a b
      match tail with
      | [] => pure ()
      | .char ',' :: more => loop n more
      | _ => throw (.basic .syntaxError)

def setup (name : String) (w : Workspace) (xs : Code) : Action Unit := do
  match name with
  | "DEFDBL" => defineDoubles xs
  | "DIM" =>
    let mut rest := xs
    for _ in [:xs.length] do
      let (s, ix, tail) ← Expression.target w rest
      expect (!ix.isEmpty)
      discard (allocate w s ix)
      if tail.isEmpty then return
      let .char ',' :: more := tail | throw (.basic .syntaxError)
      rest := spaces more
    throw (.basic .syntaxError)
  | "DEF" =>
    let ("SEG", rest) := identifier xs | throw (.basic .syntaxError)
    let (segment, tail) ← match spaces rest with
      | .char '=' :: arg => do
        let (n, tail) ← Expression.read w arg
        pure (some (← n.integer).toInt16.toUInt16.toNat, tail)
      | tail => pure (none, tail)
    updateEnv fun e => {e with segment}
    expect tail.isEmpty
  | "POKE" =>
    let (offset, rest) ← Expression.read w xs
    let word := (← offset.integer).toInt16.toUInt16.toNat
    let .char ',' :: data := rest | throw (.basic .syntaxError)
    let (byte, tail) ← Expression.read w data
    let b := (← byte.natural 255).toUInt8
    let env ← environment
    let addr := env.address word
    let remaining := env.bytes.filter (·.1 != addr)
    expect (remaining.length < 512) .memory
    updateEnv fun e => {e with bytes := (addr,b) :: remaining}
    expect tail.isEmpty
  | _ => throw (.basic .syntaxError)

def linePrompt (w : Workspace) (args : Code) : Action (String × Symbol × List Nat × Bool) := do
  let .keyword .input :: tail := args | throw (.basic .syntaxError)
  let (text, rest) ← match spaces tail with
    | .char '"' :: chars => do
      let prompt := chars.takeWhile (· != .char '"')
      let .char ';' :: more := spaces (chars.drop (prompt.length+1)) | throw (.basic .syntaxError)
      pure (expand prompt, spaces more)
    | xs => pure ("", xs)
  let (name, ix, tail) ← Expression.target w rest
  if (name.scalar ix).isNone then discard (resolve w name ix)
  expect name.kind.isNone .typeMismatch
  write text
  -- Validate trailing text only after accepting and storing the answer.
  return (text, name, ix, !tail.isEmpty)

/-- Convert each value before reading the next clause. An earlier error
must stop the later expression, which can itself warn or request a key. -/
def bounds (s : Spec.State) (args : Code) : Action Header := do
  let some (name, .char '=' :: rhs) := variable? args | throw (.basic .syntaxError)
  let (initial, tail) ← Expression.read s.work rhs
  expect (name.kind != .double) .typeMismatch
  let start ← liftEval ((← initial.number).coerceTo name.kind)
  let .keyword .to :: more := tail | throw (.basic .syntaxError)
  let (limit, rest) ← Expression.read s.work more
  let bound ← liftEval ((← limit.number).coerceTo name.kind)
  expect (s.stack.length < frameLimit) .memory
  let (step, after) ← match rest with
    | [] => pure (Datum.int 1, [])
    | .keyword .stride :: step => Expression.read s.work step
    | _ => throw (.basic .syntaxError)
  let stride ← liftEval ((← step.number).coerceTo name.kind)
  expect after.isEmpty
  return ⟨name, start, bound, stride⟩

def invalidCounter (xs : Code) : Bool :=
  match xs with
  | [] | .char ':' :: _ | .char '\'' :: _ => false
  | .char c :: _ => !c.isAlpha || textKeywords.contains (identifier xs).1
  | _ => true

/-- A filename is an expression. Evaluate it even when this session
has no disk, since it can poll for a key or raise an earlier error. -/
def runFile (device : Device) (env : Environment) (s : Spec.State) (loc : Option Nat)
    (args : Code) : Transition :=
  perform device s loc env (Expression.read s.work args) fun e st (value, _) =>
    match value with
    | .num _ => lift e (report device st loc .typeMismatch)
    | .str name =>
      if name.isEmpty then sendError device st loc e (.message "Bad file number")
      else lift e (report device st loc .file)

def runProgram (device : Device) (env : Environment) (s : Spec.State) (next : Cursor)
    (args : Code) : Transition :=
  let restart := fun target => lift env.clear (executeStatement device s next (.run target))
  match args with
  | [] => restart none
  | .char '.' :: _ => lift env (report device s next.line .syntaxError)
  | _ =>
    match lineNumber args with
    | some (n, _) => restart (some n)
    | none => runFile device env s next.line args

/-- Direct commands and stored program lines share this statement dispatcher.
All expressions use the typed parser. Control transfers and the editor use
the same continuation machinery as the numeric core. -/
def dispatch (device : Device) (env : Environment) (s : Spec.State) (pos : Cursor) :
    Transition :=
  let (stmt, rest) := Parser.splitStatement (Parser.skipSeparators pos.body)
  let next := {pos with body := rest}
  let basic := fun e => lift e (Spec.execute device s pos)
  let run := fun {α : Type} (a : Action α) => perform device s pos.line env a
  let resume := fun e st => lift e (advance device st next)
  let storeResult := fun e (s : Spec.State) w => resume e {s with work := w}
  match stmt with
  | .keyword .run :: raw => runProgram device env s next (spaces raw)
  | .keyword .new :: _ =>
    match parseStatement pos.body with
    | .ok (.new, _) => basic env.clear
    | _ => basic env
  | .keyword .cls :: raw =>
    run (Text.cls s.work (spaces raw)) fun env st _ => resume env st
  | .keyword .branch :: raw =>
    let args := spaces raw
    let (body, _) := Parser.splitStatement.split false false args
    run (do
      let (v, tail) ← Expression.read s.work body
      pure (← v.number, tail)) fun env s (v, tail) =>
        lift env (chooseArm device s next v (args.drop (body.length - tail.length)))
  | .keyword .forLoop :: raw =>
    run (bounds s (spaces raw)) fun env s h => lift env (enterLoop device s next h invalidCounter)
  | .keyword .print :: raw =>
    run (Text.print device s.work (spaces raw)) fun env st _ => resume env st
  | .keyword .letVar :: raw =>
    run (assignment s.work (spaces raw)) storeResult
  | .char _ :: _ =>
    let (name, tail) := identifier stmt
    let args := spaces tail
    match name with
    | "KEY" | "COLOR" | "LOCATE" | "SCREEN" | "WIDTH" =>
      run (Text.control name s.work args) fun e s _ => resume e s
    | "DIM" | "DEF" | "DEFDBL" | "POKE" =>
      run (setup name s.work args) fun e s _ => resume e s
    | "LINE" =>
      run (linePrompt s.work args) fun env s (msg, target, ix, trailing) =>
        .pure (.next { env, state := .answer ⟨.editing, []⟩ s ⟨msg, [], next⟩,
                       lineInput := some (target, ix, next, trailing) })
    | "CHAIN" => lift env (report device s pos.line .file)
    | _ =>
      run (assignment s.work stmt) storeResult
  | _ => basic env

def submitInput (device : Device) (env : Environment) (s : Spec.State) : Input → Transition
  | .overflow rest => emit "Overflow\r\n" (submitInput device env s rest)
  | .direct body => dispatch device env s ⟨none, body, []⟩
  | .edit line =>
    match s.work.editWith textUsed line with
    | .error d => lift env (report device s none d)
    | .ok w => lift env.clear (accept w)
  | other => lift env (processInput device s other)

/-- File commands are available only when the editor is at the prompt.
A LINE INPUT answer or a numbered program line is never a host request. -/
def fileCommand (w : Workspace) (env : Environment) (bytes : List UInt8)
    (ordinary : Unit → Transition) : Transition :=
  let current : Context := {state := .input ⟨.editing, []⟩ w, env}
  let load := fun lines =>
    match Files.load lines with
    | .error d => ProgramFile.error current d.text
    | .ok fresh => ProgramFile.prompt (σ := Context)
        {state := .input ⟨.editing, []⟩ fresh, env := env.clear}
  ProgramFile.run current load (fun _ => .ok (Files.listing w)) ordinary (Files.parse bytes)

def transition (device : Device) (ctx : Context) : Transition :=
  let env := ctx.env
  let submitted := fun w bytes => submitInput device env (submit { work := w } bytes) (parseInput bytes textKeywords)
  let core := fun _ : Unit => mapNext (fun state => {ctx with state}) (cycleWith device ctx.state)
  match ctx.state with
  | .running s =>
    match s.pending with
    | .statement pos => dispatch device env s pos
    | .submit bytes => submitted s.work bytes
    | _ => core ()
  | .input ⟨.ready, bytes⟩ w =>
    match device with
    | .terminal => fileCommand w env bytes (fun _ => submitted w bytes)
    | .file => submitted w bytes
  | .answer ⟨.ready, bytes⟩ s req =>
    match ctx.lineInput with
    | none => lift env (receiveWith textKeywords device s req bytes)
    | some (name, ix, next, trailing) =>
      let text := String.ofList (bytes.map (Char.ofNat ·.toNat))
      perform device s next.line env (Action.store s.work name ix (.str text)) fun e s w =>
        let done := {s with work := w, column := 0}
        lift e (if trailing then report device done next.line .syntaxError else advance device done next)
  | _ => core ()

/-- Interactive text mode, starting with the same transition as the terminal. -/
def runText : Context → Execution := loop (transition .terminal)

def fileDriver : Batch.Driver Context where
  initial := {}
  submit ctx line := {ctx with state := Spec.batch.submit ctx.state line}
  step := transition .file

end GWBasic.Spec.Session
