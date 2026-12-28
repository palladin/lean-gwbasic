import GWBasic.Session.Basic.Values
import GWBasic.Session.Protocol

namespace GWBasic.Session.Basic

inductive Device where
  | terminal | file
  deriving Repr, DecidableEq

def emit (s : String) (next : Cycle α) := output s.toUTF8.data.toList next

def notice (device : Device) (tag : Notice) (next : Cycle α) : Cycle α :=
  match device with
  | .terminal => next
  | .file => .impure (.notice tag) fun _ => next

def startLine (column : Nat) (next : Cycle α) : Cycle α :=
  if column == 0 then next else emit "\r\n" next

/-- An item that does not fit starts on a new line. Exactly column 80
remains distinguishable from the start of the following row. -/
def place (column : Nat) (item : String) : String × Nat :=
  if item.isEmpty then ("", column) else
  let atMargin := column == 80
  let wrap := column > 0 && !atMargin && column + item.length > 80
  let start := if wrap || atMargin then 0 else column
  let after := (start + item.length - 1) % 80 + 1
  ((if wrap then "\r\n" else "") ++ item, after)

def zone (column : Nat) : String × Nat :=
  if column ≥ 56 then ("\r\n", 0) else
  let stop := 14 * (column / 14 + 1)
  (String.ofList (List.replicate (stop - column) ' '), stop)

/-- Emit items in order. A trailing comma or semicolon keeps the line open.
If a later item fails, the preceding output is already visible. -/
def printItems (device : Device) (vars : Values) (column : Nat) (items : List PrintItem)
    (finish : Nat → Option Diagnostic → Cycle α) : Cycle α :=
  render column false items
where
  render (col : Nat) (suppressNewline : Bool) : List PrintItem → Cycle α
    | [] =>
      if suppressNewline then finish col none
      else emit (if col == 80 then "\r\n\r\n" else "\r\n") (finish 0 none)
    | .semicolon :: rest => render col true rest
    | .comma :: rest =>
      let (text, next) := zone col
      emit text (render next true rest)
    | .text value :: rest =>
      let (text, next) := place col value
      emit text (render next false rest)
    | .number expr :: rest =>
      let value := expr.eval vars
      let (text, next) := place col value.text
      let more := emit text (render next false rest)
      if col == 0 && value.fraction.isEmpty && rest.isEmpty then notice device .integer more
      else more
    | .invalid error :: _ => finish col (some error)

end GWBasic.Session.Basic
