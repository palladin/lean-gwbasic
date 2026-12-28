import GWBasic.Semantics.Program
import GWBasic.Session.Limits

/-! Key-by-key device effects and the common fuelled session loop. -/

namespace GWBasic.Session

inductive Key where
  | text (byte : UInt8) (printable : 32 ≤ byte.toNat ∧ byte.toNat ≤ 126)
  | backspace
  | enter
  | eof
  deriving Repr, DecidableEq

/-- File devices receive layout and diagnostic boundaries explicitly. -/
inductive Notice where
  | integer | diagnostic
  deriving Repr, DecidableEq

inductive Effect : Type → Type where
  | step : Effect Unit
  | readKey : Effect Key
  | checkBreak : Effect Bool
  | writeByte (byte : UInt8) : Effect Unit
  | clearScreen : Effect Unit
  | notice (tag : Notice) : Effect Unit

/-- The banner reports the program storage available at startup. -/
def banner : List UInt8 :=
  s!"GW-BASIC for Lean  0.1.0\r\n{programCapacity} Bytes free\r\n".toUTF8.data.toList

inductive Fault where
  | cpu (message : String)
  | instructionLimit
  deriving Repr, DecidableEq

abbrev Result := Except Fault Unit

inductive Control (σ : Type) where
  | next (state : σ)
  | done (result : Result)

abbrev Cycle (σ : Type) := Freer Effect (Control σ)
abbrev Execution := Program Effect Result

/-- Rewrap the state after a transition, retaining every effect and reply. -/
def resumeInput (wrap : σ → τ) : Cycle σ → Cycle τ
  | .pure (.next s) => .pure (.next (wrap s))
  | .pure (.done r) => .pure (.done r)
  | .impure op k => .impure op fun a => resumeInput wrap (k a)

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

end GWBasic.Session
