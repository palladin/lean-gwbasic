import Reference.Interpreter.Execute

namespace GWBasic.Reference

/-- Continue at the next state or return the statement's final outcome. -/
def Control.resume (self : BasicState → Program BasicEffect Outcome) :
    Control → Program BasicEffect Outcome
  | .next state => self state
  | .done outcome => pure outcome

/-- Each call dispatches exactly one statement from the current state. -/
def interpret : BasicState → Program BasicEffect Outcome :=
  Program.fix body
where
  body self state := execute state >>= Control.resume self

/-- An empty listing halts without dispatching a statement. -/
def interpretListing (program : Listing) : Program BasicEffect Outcome :=
  match BasicState.initial? program with
  | some state => interpret state
  | none => pure .halted

end GWBasic.Reference
