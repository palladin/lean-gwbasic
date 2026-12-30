import GWBasic.Spec.Expression
import GWBasic.Core.Glyphs

namespace GWBasic.Spec.Text

open Core Action

structure Field where
  before : String
  places : Nat
  width : Nat
  after : String

/-- A fixed decimal field and its literal margins repeat for every item. -/
def field (mask : String) : Action Field := do
  let before := mask.toList.takeWhile (· != '#')
  let xs := mask.toList.drop before.length
  let whole := (xs.takeWhile (· == '#')).length
  expect (whole != 0) .illegal
  let rest := xs.drop whole
  let decimals := if rest.head? == some '.' then
      1 + (rest.tail.takeWhile (· == '#')).length else 0
  expect (whole + decimals ≤ 24) .illegal
  return ⟨String.ofList before, decimals - 1, whole + decimals, String.ofList (rest.drop decimals)⟩

def row (width : Nat) (item : String) : Action Unit := do
  if item.isEmpty then return
  let col ← column
  let wrap := col > 0 && col != width && col + item.length > width
  let start := if wrap || col == width then 0 else col
  if wrap then write "\r\n"
  write (item.map displayChar)
  setColumn ((start + item.length - 1) % width + 1)

def endPrint (width : Nat) : Action Unit := do
  if (← column) == width then write "\r\n"
  write "\r\n"
  setColumn 0

/-- USING consumes the remaining print list. The mask is checked
before the semicolon and the first value is required. -/
def printUsing (w : Workspace) (width : Nat) (args : Code) : Action Unit := do
  let (value, tail) ← Expression.read w args
  let mask ← value.string
  expect (!mask.isEmpty) .illegal
  let .char ';' :: more := tail | throw (.basic .syntaxError)
  let fmt ← field mask
  let mut rest := spaces more
  for _ in [:more.length + 1] do
    let (x, after) ← Expression.read w rest
    let num := fixedField (← x.number) fmt.places fmt.width
    row width (fmt.before ++ num ++ fmt.after)
    match after with
    | .char ';' :: next | .char ',' :: next =>
      rest := spaces next
      if rest.isEmpty then return
    | _ =>
      endPrint width
      return ← expect after.isEmpty
  throw (.basic .syntaxError)

def print (device : Device) (w : Workspace)
    (items : Code) : Action Unit := do
  let env ← environment
  let mut rest := items
  let mut trailing := false
  for _ in [:items.length] do
    match rest with
    | [] => break
    | .char separator :: more =>
      if separator == ';' || separator == ',' then
        if separator == ',' then
          let (text, c) := zone (← column)
          write text
          setColumn c
        rest := spaces more
        trailing := true
        continue
    | _ => pure ()
    trailing := false
    if let ("USING", tail) := identifier rest then
      return ← printUsing w env.width tail
    if let ("SPC", tail) := identifier rest then
      let .char '(' :: args := spaces tail | throw (.basic .syntaxError)
      let (x, .char ')' :: more) ← Expression.read w args | throw (.basic .syntaxError)
      row env.width (String.ofList (List.replicate (← x.natural 255) ' '))
      rest := spaces more
      trailing := true
      continue
    let (x, more) ← Expression.read w rest
    rest := more
    match x with
    | .str text => row env.width text
    | .num v =>
      if device == .file && (← column) == 0 && rest.isEmpty && v.integerRow then
        request (.notice .integer)
      row env.width v.text
  expect rest.isEmpty
  unless trailing do endPrint env.width

def arguments (w : Workspace) (xs : Code) (width : Bool) :
    Action (List (Option Nat)) := do
  let mut out := []
  let mut rest := spaces xs
  for _ in [:4] do
    expect (out.length < 3)
    expect (!rest.isEmpty) .missing
    if rest.head? == some (.char ',') then
      out := none :: out
    else
      let (v, tail) ← Expression.read w rest
      out := some (← v.natural 255) :: out
      rest := tail
    if rest.isEmpty then break
    let .char ',' :: tail := rest
      | throw (.basic (if width && out.length == 1 then .illegal else .syntaxError))
    rest := spaces tail
  expect rest.isEmpty
  return out.reverse

def colorCode (n : Nat) :=
  [0,4,2,6,1,5,3,7][n % 8]?.getD 0

/-- Convert the mode before checking the optional trailing comma.
Mode 1 leaves the text page alone. -/
def cls (w : Workspace) (args : Code) : Action Unit := do
  let (mode, rest) ← match args with
    | [] | .char ',' :: _ => pure (0, args)
    | _ => do
      let (v, tail) ← Expression.read w args
      pure (← v.natural 2, tail)
  let tail ← match rest with
    | [] => pure []
    | .char ',' :: more => pure (spaces more)
    | _ => throw (.basic .illegal)
  unless mode == 1 do
    if (← environment).keyBar then request .clearScreen
    else write "\x1b[2J\x1b[H"
    setColumn 0
  expect tail.isEmpty

/-- KEY changes the bar when ON or OFF is read. A trailing token
is a separate syntax error, after the screen change. -/
def key (args : Code) : Action Unit := do
  let (mode, rest) := identifier (spaces args)
  expect (mode == "OFF" || mode == "ON")
  if mode == "OFF" then write "\x1b[r\x1b[2J\x1b[H"
  else request .clearScreen
  updateEnv fun e => {e with keyBar := mode == "ON"}
  setColumn 0
  expect (spaces rest).isEmpty

def control (name : String) (w : Workspace)
    (args : Code) : Action Unit := do
  let env ← environment
  if name == "KEY" then return ← key args
  if (spaces args).isEmpty then
    if name == "LOCATE" then return
    if name == "COLOR" then throw (.basic .illegal)
  let fields ← arguments w args (name == "WIDTH")
  let first := fields[0]?.join
  let second := fields[1]?.join
  let third := fields[2]?.join
  match name with
  | "SCREEN" =>
    expect (first == some 0) .illegal
  | "WIDTH" =>
    let width := first.getD 0
    expect (width == 40 || width == 80) .illegal
    updateEnv fun e => {e with width}
    setColumn 0
  | "COLOR" =>
    if let some fg := first then
      expect (fg < 32) .illegal
      let base := if fg % 16 < 8 then 30 else 90
      write s!"\x1b[{if fg ≥ 16 then 5 else 25};{base + colorCode fg}m"
    if let some bg := second then
      expect (bg < 8) .illegal
      write s!"\x1b[{40 + colorCode bg}m"
  | "LOCATE" =>
    expect (first.all (fun r => r > 0 && r ≤ 25) && second.all (fun c => c > 0 && c ≤ env.width)
        && third.all (· ≤ 1)) .illegal
    match first, second with
    | some r, some c => write s!"\x1b[{r};{c}H"
    | some r, none => write s!"\x1b[{r}d"
    | none, some c => write s!"\x1b[{c}G"
    | _, _ => pure ()
    if let some cursor := third then
      write (if cursor == 0 then "\x1b[?25l" else "\x1b[?25h")
    if let some c := second then setColumn (c-1)
  | _ => throw (.basic .syntaxError)

end GWBasic.Spec.Text
