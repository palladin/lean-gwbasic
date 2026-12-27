import GWBasic.Semantics.Program

/-! The first interactive session. A keyboard reply is one key, never a
pre-edited string. Keep the submitted bytes until the next prompt. -/

namespace GWBasic.Session

inductive Key where
  | text (byte : UInt8) (printable : 32 ≤ byte.toNat ∧ byte.toNat ≤ 126)
  | backspace
  | enter
  | eof
  deriving Repr, DecidableEq

inductive Effect : Type → Type where
  | step : Effect Unit
  | readKey : Effect Key
  | writeByte (byte : UInt8) : Effect Unit
  | clearScreen : Effect Unit

inductive Phase where
  | startup
  | ready
  | editing
  deriving Repr, DecidableEq

structure State where
  phase : Phase
  line : List UInt8
  deriving Repr, DecidableEq

def boot : State := ⟨.startup, []⟩

def capacity : Nat := 255

/-- Identify this implementation and report the actual editor capacity. -/
def banner : List UInt8 :=
  s!"GW-BASIC for Lean  0.1.0\r\n{capacity} Bytes free in line buffer\r\n".toUTF8.data.toList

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

def output (bytes : List UInt8) (rest : Cycle σ) : Cycle σ :=
  bytes.foldr (fun b t => .impure (.writeByte b) (fun _ => t)) rest

/-- Editing at the end of one ASCII line. The echo uses BS, space, BS
to erase a character on a serial terminal. A full buffer rings the bell. -/
def edit (line : List UInt8) : Key → Cycle State
  | .eof => .pure (.done (.ok ()))
  | .enter => output [13, 10] (.pure (.next ⟨.ready, line⟩))
  | .backspace =>
    if line.length = 0 then .pure (.next ⟨.editing, line⟩)
    else output [8, 32, 8] (.pure (.next ⟨.editing, line.dropLast⟩))
  | .text byte _ =>
    if line.length < capacity then
      output [byte] (.pure (.next ⟨.editing, line ++ [byte]⟩))
    else output [7] (.pure (.next ⟨.editing, line⟩))

def prompt : Cycle State := output [79, 107, 13, 10] (.pure (.next ⟨.editing, []⟩))

def clear (rest : Cycle State) : Cycle State :=
  .impure .clearScreen fun _ => rest

namespace Direct

def skipSpaces (bytes : List UInt8) := bytes.dropWhile (· == 32)

/-- The display is text-only. CLS 1 is valid and leaves it unchanged. -/
inductive ClsAction where
  | clear | noOp
  deriving Repr, DecidableEq

def parseMode (bytes : List UInt8) : Option ClsAction :=
  match skipSpaces bytes with
  | [] => some .clear
  | b :: rest =>
    if !(skipSpaces rest).isEmpty then none
    else if b == 48 || b == 50 then some .clear
    else if b == 49 then some .noOp
    else none

def parseEnd : List UInt8 → Option ClsAction
  | [] => some .clear
  | b :: rest => if b == 32 then parseMode rest else none

/-- Parse standalone CLS with an optional literal argument. The space
before the argument distinguishes CLS 1 from the identifier CLS1. -/
def parseCls (bytes : List UInt8) : Option ClsAction :=
  match skipSpaces bytes with
  | c :: l :: s :: rest =>
    if (c == 67 || c == 99) && (l == 76 || l == 108) && (s == 83 || s == 115)
    then parseEnd rest else none
  | _ => none

def clearsText : Option ClsAction → Bool
  | some .clear => true
  | some .noOp | none => false

end Direct

def cycle : State → Cycle State
  | ⟨.startup, _⟩ => clear (output banner prompt)
  | ⟨.ready, line⟩ => if Direct.clearsText (Direct.parseCls line) then clear prompt else prompt
  | ⟨.editing, line⟩ => .impure .readKey (edit line)

/-- A finite transition can issue several requests before its next boundary. -/
def resume (self : σ → Execution) : Cycle σ → Execution
  | .pure (.done result) => pure result
  | .pure (.next state) => self state
  | .impure op k => do
    let reply ← Program.send op
    resume self (k reply)

def tick (transition : σ → Cycle σ) (s : σ) : Cycle σ :=
  .impure .step fun _ => transition s

/-- One unit of recursion fuel per prompt or keyboard request. -/
def loop (transition : σ → Cycle σ) : σ → Execution :=
  Program.fix fun self s => resume self (tick transition s)

def session : State → Execution := loop cycle

end GWBasic.Session
