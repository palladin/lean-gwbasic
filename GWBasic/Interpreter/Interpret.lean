import GWBasic.Interpreter.Execute

namespace GWBasic

/-- Each call dispatches exactly one statement from the current state. -/
def interpret : BasicState → Program BasicEffect Outcome :=
  Program.fix fun self state => do
    match ← execute state with
    | .next next => self next
    | .done outcome => return outcome

/-- An empty listing halts without dispatching a statement. -/
def interpretListing (program : Listing) : Program BasicEffect Outcome :=
  match BasicState.initial? program with
  | some state => interpret state
  | none => pure .halted

end GWBasic
