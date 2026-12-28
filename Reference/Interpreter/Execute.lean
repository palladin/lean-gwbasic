import Reference.Language.Effects
import Reference.Language.State
import GWBasic.Core.Program

namespace GWBasic.Reference

inductive Control where
  | next (state : BasicState)
  | done (outcome : Outcome)
  deriving Repr, DecidableEq

/-- Advance to the next statement, possibly on the same line. -/
def fallThrough (state : BasicState) (env : Environment) : Control :=
  match state.program.statements[state.index + 1]? with
  | some _ => .next { state with index := state.index + 1, env }
  | none => .done .halted

/-- Execute one statement. Falling off the listing halts immediately. -/
def execute (state : BasicState) : Program BasicEffect Control := do
  let some (line, stmt) := state.program.statements[state.index]?
    | return .done .halted
  Program.send .step
  match stmt with
  | .assign dest expr =>
    return fallThrough state (state.env.set dest (expr.eval state.env))
  | .print expr =>
    Program.send (.printInt (expr.eval state.env))
    return fallThrough state state.env
  | .goto target =>
    match state.program.findLine? target with
    | some index => return .next { state with index }
    | none => return .done (.undefinedLine target line)
  | .endProgram => return .done .halted
  | .skip => return fallThrough state state.env
  | .invalid err => return .done (.statementError err line)

end GWBasic.Reference
