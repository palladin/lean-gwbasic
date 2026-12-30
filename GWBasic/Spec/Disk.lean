import GWBasic.Core.DiskTokens
import GWBasic.Spec.Numeric.Format

namespace GWBasic.Spec.Disk

/-! Read unprotected BASICA files as numbered lines. The link words are
addresses in the saving machine's memory. Only the zero end link matters.
Embedded zero bytes in numbers are consumed by their token, never as EOL. -/

private abbrev Reader := StateT (List UInt8) (Except String)

private def byte : Reader Nat := do
  let b :: rest ← get | throw "Truncated tokenized BASIC file"
  set rest
  return b.toNat

private def little (size : Nat) : Reader Nat := do
  let mut bits := 0
  for i in [:size] do bits := bits + ((← byte) <<< (8*i))
  return bits

private def number (v : Value) :=
  (if v.negative then "-" else "") ++ v.magnitudeText true

private def token (b : Nat) : Reader String := do
  match b with
  | 0x0b => return "&O" ++ String.ofList (Nat.toDigits 8 (← little 2))
  | 0x0c => return "&H" ++ (String.ofList (Nat.toDigits 16 (← little 2))).toUpper
  | 0x0e => return toString (← little 2)
  | 0x0f => return toString (← byte)
  | 0x1c => return toString (← little 2).toUInt16.toInt16
  | 0x1d => return number (.single ⟨(← little 4).toUInt32⟩)
  | 0x1f => return number (.double ⟨(← little 8).toUInt64⟩)
  | _ =>
    if 0x11 ≤ b && b ≤ 0x1b then return toString (b - 0x11)
    if 32 ≤ b && b < 127 then return String.singleton (Char.ofNat b)
    let id ← if b ≥ 0xfd then do pure (b*256 + (← byte)) else pure b
    let some text := Core.diskTokens.lookup id
      | throw s!"Unsupported BASIC token {id}"
    return text

private def line : Reader String := do
  let mut text := toString (← little 2) ++ " "
  for _ in [:256] do
    let b ← byte
    if b == 0 then return text
    -- BASICA inserts a colon before ELSE, as does our tokenizer.
    if b == 0xa1 && text.endsWith ":" then text := (text.dropEnd 1).copy
    text := text ++ (← token b)
    if text.utf8ByteSize > 255 then throw "Line buffer overflow"
  throw "Line buffer overflow"

private def listing (limit : Nat) : Reader String := do
  let mut rows := []
  for _ in [:limit] do
    if (← little 2) == 0 then return String.join rows.reverse
    rows := ((← line) ++ "\n") :: rows
  throw "Missing end of tokenized BASIC file"

def read (data : ByteArray) : Except String String := do
  if data[0]? == some 0xff then
    return (← (listing data.size).run data.data.toList.tail).1
  if data[0]? == some 0xfe then throw "Protected BASIC files are unsupported"
  let some text := String.fromUTF8? data | throw "Expected ASCII text"
  return text

end GWBasic.Spec.Disk
