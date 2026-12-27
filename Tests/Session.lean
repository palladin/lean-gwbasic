import GWBasic.Session.AArch64.Correctness
import GWBasic.Session.Terminal

namespace GWBasic.Session.Tests

open GWBasic.Session.AArch64 (initial runKraken)

private def a : Key := .text 65 (by decide)
private def b : Key := .text 66 (by decide)
private def c : Key := .text 67 (by decide)

#guard Terminal.key? 31 == none && Terminal.key? 65 == some a
#guard Terminal.key? 8 == some .backspace && Terminal.key? 127 == some .backspace
#guard Terminal.key? 13 == some .enter && Terminal.key? 10 == some .enter
#guard Terminal.key? 4 == some .eof
#guard Terminal.keyBar 7 == ""
#guard Terminal.keyBar 40 |>.contains "5\x1b[7mCONT←"
#guard !(Terminal.keyBar 40).contains "LPT1"
#guard (Terminal.keyBar 80).contains "0\x1b[7mSCREEN"
#guard (Terminal.clearSequence 25 80).contains "\x1b[2J\x1b[H\x1b[1;24r\x1b[25;1H"
#guard (Terminal.clearSequence 25 80).endsWith "\x1b[H\x1b[?25h"

/-- Fail if the session requests a key after the supplied transcript. -/
private def replay : Freer Effect α → List Key → Option (List UInt8 × α)
  | .pure result, [] => some ([], result)
  | .pure _, _ :: _ => none
  | .impure .step k, keys => replay (k ()) keys
  | .impure .clearScreen k, keys => do
    let (tail, result) ← replay (k ()) keys
    return (12 :: tail, result)
  | .impure .readKey _, [] => none
  | .impure .readKey k, key :: keys => replay (k key) keys
  | .impure (.writeByte byte) k, keys => do
    let (tail, result) ← replay (k ()) keys
    return (byte :: tail, result)

private def prompt : List UInt8 := [79, 107, 13, 10]
private def startup : List UInt8 := [12] ++ banner ++ prompt

#guard String.fromUTF8? (ByteArray.mk banner.toArray) ==
  some "GW-BASIC for Lean  0.1.0\r\n255 Bytes free in line buffer\r\n"

private def check (keys : List Key) (fuel : Nat) (expected : List UInt8) (closed : Bool) : Bool :=
  [session boot, runKraken initial].all fun p =>
    match replay (p.run fuel) keys with
    | some (bytes, .done (.ok ())) => closed && bytes == expected
    | some (bytes, .outOfFuel) => !closed && bytes == expected
    | _ => false

-- Each prompt and key consumes one step. The output bytes cost no fuel.
#guard check [] 0 [] false
#guard check [] 1 startup false
#guard check [.eof] 2 startup true
#guard check [.enter] 2 (startup ++ [13, 10]) false
#guard check [.backspace, .enter, .eof] 5 (startup ++ [13, 10] ++ prompt) true
#guard check [a, b, .backspace, c, .enter, .eof] 8
  (startup ++ [65, 66, 8, 32, 8, 67, 13, 10] ++ prompt) true

-- The prompt clears the old line. The first Backspace after it is silent.
#guard check [a, .enter, .backspace, b, .enter, .eof] 9
  (startup ++ [65, 13, 10] ++ prompt ++ [66, 13, 10] ++ prompt) true

-- A full line rejects a byte with BEL. Erasing frees exactly one slot.
#guard check (List.replicate 255 a ++ [b, .backspace, c, .eof]) 260
  (startup ++ List.replicate 255 65 ++ [7, 8, 32, 8, 67]) true

-- A submitted command may clear the screen once. It never repeats the banner.
private def direct (line : String) (clears : Bool) : Bool :=
  let bytes := line.toUTF8.data.toList
  let keys := bytes.filterMap Terminal.key?
  let response := if clears then 12 :: prompt else prompt
  check (keys ++ [.enter, .eof]) (keys.length + 4)
    (startup ++ bytes ++ [13, 10] ++ response) true

#guard ["CLS", " cls  ", "ClS 0", "cls 2"].all (direct · true)
-- CLS 1 is a valid no-op in text mode. Invalid input still parses as none.
#guard Direct.parseCls "CLS  1  ".toUTF8.data.toList == some .noOp
#guard direct "CLS  1  " false
#guard Direct.parseCls "CLS1".toUTF8.data.toList == none
#guard Direct.parseCls "CLS 3".toUTF8.data.toList == none
#guard ["CL", "CLSA", "CLS1", "XCLS", "C LS", "CLS 3", "CLS 01", "CLS 1x"].all (direct · false)
#guard direct (String.ofList (List.replicate 252 ' ') ++ "CLS") true
#guard direct (String.ofList (List.replicate 255 ' ')) false
#guard check (("CLX\x08S\rCLS\r".toUTF8.data.toList.filterMap Terminal.key?) ++ [.eof]) 14
  (startup ++ [67, 76, 88, 8, 32, 8, 83, 13, 10, 12] ++ prompt ++
    [67, 76, 83, 13, 10, 12] ++ prompt) true

private def submit (transition : σ → Cycle σ) (start : σ) : Option σ := do
  let some (_, .next s) := replay (transition start) [] | none
  let mut state := s
  for key in [a, b, Key.backspace, c, Key.enter] do
    let some (_, .next t) := replay (transition state) [key] | none
    state := t
  return state

-- Inspect both representations before the next prompt discards the line.
#guard submit cycle boot == some ⟨.ready, [65, 67]⟩
#guard (submit AArch64.cycle initial).any fun t =>
  AArch64.PC.decode t.pc == .ready && t.data.regs.X19 == 0x602 &&
    Mem.loadBytes t.data.dmem 0x600 2 == some [65, 67]

-- A broken machine cannot turn a failed store into a successful echo.
private def detectsBadBuffer : Bool := Id.run do
  let some (_, .next s) := replay (AArch64.cycle initial) [] | return false
  let some ([], .done (.error (.cpu _))) :=
    replay (AArch64.cycle { s with data.dmem := ∅ }) [a] | return false
  return true

#guard detectsBadBuffer

example : Agree (session boot).run (runKraken initial).run := AArch64.boot_correct

end GWBasic.Session.Tests
