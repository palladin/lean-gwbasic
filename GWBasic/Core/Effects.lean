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

end GWBasic.Core
