import GWBasic.Language.Effects
import GWBasic.Language.State
import GWBasic.Semantics.Program

namespace GWBasic

inductive Control where
  | next (state : BasicState)
  | done (outcome : Outcome)
  deriving Repr, DecidableEq

/-- Execute one statement. Falling off the listing halts immediately. -/
def execute (state : BasicState) : Program BasicEffect Control := do
  let some stmt := state.program.lookup? state.pc
    | return .done (.undefinedLine state.pc)
  Program.send .step
  match stmt with
  | .print value =>
    Program.send (.printInt value)
    match state.program.next? state.pc with
    | some pc => return .next { state with pc }
    | none => return .done .halted
  | .goto target =>
    match state.program.lookup? target with
    | some _ => return .next { state with pc := target }
    | none => return .done (.undefinedLine target)
  | .endProgram => return .done .halted

end GWBasic
