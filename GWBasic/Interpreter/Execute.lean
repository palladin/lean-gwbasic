import GWBasic.Language.Effects
import GWBasic.Language.State
import GWBasic.Semantics.Program

namespace GWBasic

inductive Control where
  | next (state : BasicState)
  | done (outcome : Outcome)
  deriving Repr, DecidableEq

/-- PRINT and LET both fall through, with the environment after the statement. -/
def fallThrough (state : BasicState) (env : Environment) : Control :=
  match state.program.next? state.pc with
  | some pc => .next { state with pc, env }
  | none => .done .halted

/-- Execute one statement. Falling off the listing halts immediately. -/
def execute (state : BasicState) : Program BasicEffect Control := do
  let some stmt := state.program.lookup? state.pc
    | return .done (.undefinedLine state.pc)
  Program.send .step
  match stmt with
  | .assign dest expr =>
    return fallThrough state (state.env.set dest (expr.eval state.env))
  | .print expr =>
    Program.send (.printInt (expr.eval state.env))
    return fallThrough state state.env
  | .goto target =>
    match state.program.lookup? target with
    | some _ => return .next { state with pc := target }
    | none => return .done (.undefinedLine target)
  | .endProgram => return .done .halted

end GWBasic
