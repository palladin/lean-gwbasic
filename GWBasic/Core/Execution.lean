import GWBasic.Core.Effects
import GWBasic.Core.Program

namespace GWBasic.Core

inductive Control (σ : Type) where
  | next (state : σ)
  | done (result : Result)

abbrev Cycle (σ : Type) := Freer Effect (Control σ)
abbrev Execution := Program Effect Result
abbrev Tree := Freer Effect (RunResult Result)

/-- Rewrap the state after a transition, retaining every effect and reply. -/
def mapNext (wrap : σ → τ) : Cycle σ → Cycle τ
  | .pure (.next s) => .pure (.next (wrap s))
  | .pure (.done r) => .pure (.done r)
  | .impure op k => .impure op fun a => mapNext wrap (k a)

def output (bytes : List UInt8) (rest : Cycle σ) : Cycle σ :=
  bytes.foldr (fun b t => .impure (.writeByte b) (fun _ => t)) rest

def clear (rest : Cycle σ) : Cycle σ :=
  .impure .clearScreen fun _ => rest

/-- A finite transition can issue several requests before its next boundary. -/
def resume (self : σ → Execution) : Cycle σ → Execution
  | .pure (.done result) => pure result
  | .pure (.next state) => self state
  | .impure op k => do
    let reply ← Program.send op
    resume self (k reply)

def tick (transition : σ → Cycle σ) (s : σ) : Cycle σ :=
  .impure .step fun _ => transition s

/-- One unit of recursion fuel per keyboard, dispatch or statement cycle. -/
def loop (transition : σ → Cycle σ) : σ → Execution :=
  Program.fix fun self s => resume self (tick transition s)

end GWBasic.Core
