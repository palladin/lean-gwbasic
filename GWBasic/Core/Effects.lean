import GWBasic.Core.Limits

/-! Keyboard, screen and file requests shared by the two interpreters. -/

namespace GWBasic.Core

/-- Terminal and file runs share the request type and use different display conventions. -/
inductive Device where
  | terminal | file
  deriving Repr, DecidableEq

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

/-- INKEY$ can return immediately with no key. A closed input stream is
distinct from a live keyboard with no pending keystrokes. -/
inductive Poll where
  | idle
  | byte (value : UInt8)
  | closed
  deriving Repr, DecidableEq

/-- File reads distinguish missing files from malformed text and I/O errors. -/
inductive FileRead where
  | text (source : String)
  | missing
  | invalid
  | failed
  deriving Repr, DecidableEq

inductive Effect : Type → Type where
  | step : Effect Unit
  | readKey : Effect Key
  | checkBreak : Effect Bool
  | writeByte (byte : UInt8) : Effect Unit
  | clearScreen : Effect Unit
  | notice (tag : Notice) : Effect Unit
  | pollKey : Effect Poll
  | loadText (path : String) : Effect FileRead
  | saveText (path source : String) : Effect Bool

/-- The banner reports the program storage available at startup. -/
def banner : List UInt8 :=
  s!"GW-BASIC for Lean  0.2.0\r\n{programCapacity} Bytes free\r\n".toUTF8.data.toList

inductive Fault where
  | cpu (message : String)
  | instructionLimit
  deriving Repr, DecidableEq

abbrev Result := Except Fault Unit

end GWBasic.Core
