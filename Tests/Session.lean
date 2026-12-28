import GWBasic.Session.Spec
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
#guard Terminal.shortcut "OP" == "LIST " && Terminal.shortcut "[11~" == "LIST "
#guard Terminal.shortcut "OQ" == "RUN\r" && Terminal.shortcut "[12~" == "RUN\r"
#guard Terminal.shortcut "[A" == ""
#guard Terminal.keyBar 7 == ""
#guard Terminal.keyBar 40 |>.contains "5\x1b[7mCONT←"
#guard !(Terminal.keyBar 40).contains "LPT1"
#guard (Terminal.keyBar 80).contains "0\x1b[7mSCREEN"
#guard (Terminal.clearSequence 25 80).contains "\x1b[2J\x1b[H\x1b[1;24r\x1b[25;1H"
#guard (Terminal.clearSequence 25 80).endsWith "\x1b[H\x1b[?25h"

/-- Fail if the session requests a key after the supplied transcript. -/
private def replayWithBreak (stop : Bool) : Freer Effect α → List Key → Option (List UInt8 × α)
  | .pure result, [] => some ([], result)
  | .pure _, _ :: _ => none
  | .impure (.notice _) _, _ => none
  | .impure .checkBreak k, keys => replayWithBreak false (k stop) keys
  | .impure .step k, keys => replayWithBreak stop (k ()) keys
  | .impure .clearScreen k, keys => do
    let (tail, result) ← replayWithBreak stop (k ()) keys
    return (12 :: tail, result)
  | .impure .readKey _, [] => none
  | .impure .readKey k, key :: keys => replayWithBreak stop (k key) keys
  | .impure (.writeByte byte) k, keys => do
    let (tail, result) ← replayWithBreak stop (k ()) keys
    return (byte :: tail, result)

private def replay {α : Type} := @replayWithBreak α false

private def prompt : List UInt8 := [79, 107, 13, 10]
private def startup : List UInt8 := [12] ++ banner ++ prompt

#guard String.fromUTF8? (ByteArray.mk banner.toArray) ==
  some "GW-BASIC for Lean  0.1.0\r\n60300 Bytes free\r\n"

private def check (keys : List Key) (fuel : Nat) (expected : List UInt8) (closed : Bool) : Bool :=
  [session boot, runKraken initial].all fun p =>
    match replay (p.run fuel) keys with
    | some (bytes, .done (.ok ())) => closed && bytes == expected
    | some (bytes, .outOfFuel) => !closed && bytes == expected
    | _ => false

-- The safety check looks at actual Kraken operands and label addresses.
private def supported (ins : Kraken.AArch64.Instr) : Bool := Engine.supported Engine.program 0 ins
#guard Engine.checkedProgram.isOk
#guard !supported ⟨.W64, .B (.label "unknown_label")⟩
#guard !supported ⟨.W64, .MOVZ .X30 (.int64 1) .LSL0⟩
#guard !supported ⟨.W64, .RET .X2⟩
#guard !supported ⟨.W64, .MOVZ .X25 (.int64 0) .LSL0⟩
#guard supported ⟨.W64, .RET .X28⟩

private def bytes (s : String) := s.toUTF8.data.toList
private def syntaxError := bytes "Syntax error\r\n" ++ prompt

-- Startup, key reads and line dispatch each cost a step. Output costs no fuel.
#guard check [] 0 [] false
#guard check [] 1 startup false
#guard check [.eof] 2 startup true
#guard check [.enter] 2 (startup ++ [13, 10]) false
#guard check [.backspace, .enter, .eof] 5 (startup ++ [13, 10]) true
#guard check [a, b, .backspace, c, .enter, .eof] 8
  (startup ++ [65, 66, 8, 32, 8, 67, 13, 10] ++ syntaxError) true

-- The prompt clears the old line. The first Backspace after it is silent.
#guard check [a, .enter, .backspace, b, .enter, .eof] 9
  (startup ++ [65, 13, 10] ++ syntaxError ++ [66, 13, 10] ++ syntaxError) true

-- A full line rejects a byte with BEL. Erasing frees exactly one slot.
#guard check (List.replicate 255 a ++ [b, .backspace, c, .eof]) 260
  (startup ++ List.replicate 255 65 ++ [7, 8, 32, 8, 67]) true

-- A submitted command may clear the screen once. It never repeats the banner.
private def direct (line response : String) : Bool :=
  let keys := (bytes line).filterMap Terminal.key?
  check (keys ++ [.enter, .eof]) (keys.length + 4)
    (startup ++ bytes (line ++ "\r\n" ++ response)) true

#guard ["CLS", " cls  ", "ClS 0", "cls 2"].all (direct · "\x0cOk\r\n")
#guard direct "CLS  1  " "Ok\r\n"
#guard direct "CLS 3" "Illegal function call\r\nOk\r\n"
#guard ["CL", "CLSA", "CLS1", "XCLS", "C LS", "CLS 1x"].all
  (direct · "Syntax error\r\nOk\r\n")
#guard direct (String.ofList (List.replicate 252 ' ') ++ "CLS") "\x0cOk\r\n"
#guard direct (String.ofList (List.replicate 255 ' ')) ""
#guard check (("CLX\x08S\rCLS\r".toUTF8.data.toList.filterMap Terminal.key?) ++ [.eof]) 14
  (startup ++ [67, 76, 88, 8, 32, 8, 83, 13, 10, 12] ++ prompt ++
    [67, 76, 83, 13, 10, 12] ++ prompt) true

/-- Exact bytes, including echo, CRLF, and the absence of an Ok after edits. -/
private def transcript (typed shown : String) (stop := false) : Bool :=
  let keys := (bytes typed).filterMap Terminal.key? ++ [.eof]
  [session boot, runKraken initial].all fun p =>
    match replayWithBreak stop (p.run (keys.length + 64)) keys with
    | some (actual, .done (.ok ())) => actual == startup ++ bytes shown
    | _ => false

#guard transcript "30 END\r10 ? \"Hi\";\r20 ? 7\rLIST\rRUN\r20\rRUN\rNEW\rLIST\r"
  ("30 END\r\n10 ? \"Hi\";\r\n20 ? 7\r\nLIST\r\n" ++
   "10 PRINT \"Hi\";\r\n20 PRINT 7\r\n30 END\r\nOk\r\nRUN\r\nHi 7 \r\nOk\r\n" ++
   "20\r\nRUN\r\nHi\r\nOk\r\nNEW\r\nOk\r\nLIST\r\nOk\r\n")
#guard transcript "10 CLS:PRINT \"one\"\rRUN\rLIST\r"
  "10 CLS:PRINT \"one\"\r\nRUN\r\n\x0cone\r\nOk\r\nLIST\r\n10 CLS:PRINT \"one\"\r\nOk\r\n"
#guard transcript "10 GOTO 30\r20 BAD\r30 PRINT 1+\rRUN\rRUN 20\r\x08\x08\x08END\rRUN 20\r"
  ("10 GOTO 30\r\n20 BAD\r\n30 PRINT 1+\r\nRUN\r\nMissing operand in 30\r\nOk\r\n" ++
   "RUN 20\r\nSyntax error in 20\r\nOk\r\n20 BAD\x08 \x08\x08 \x08\x08 \x08END\r\nRUN 20\r\nOk\r\n")
#guard transcript "10 ?7\rEDIT .\r\x089\rEDIT 10\r0\rRUN\r"
  "10 ?7\r\nEDIT .\r\n10 PRINT 7\x08 \x089\r\nEDIT 10\r\n10 PRINT 90\r\nRUN\r\n 90 \r\nOk\r\n"
-- Re-submit an expanded line exactly as EDIT displays it.
#guard transcript "10 ?&h000a;3.40;3.000\rEDIT 10\r\rRUN\r"
  ("10 ?&h000a;3.40;3.000\r\nEDIT 10\r\n10 PRINT &HA;3.4;3!\r\n" ++
   "RUN\r\n 10  3.4  3 \r\nOk\r\n")
#guard transcript "A=9\rRUN X\r?A\r"
  "A=9\r\nOk\r\nRUN X\r\nType mismatch\r\nOk\r\n?A\r\n 9 \r\nOk\r\n"
#guard direct "?\"ok\";1+" "ok\r\nMissing operand\r\nOk\r\n"
#guard direct "EDIT 2" "Undefined line number\r\nOk\r\n"
#guard transcript "10 GOTO 10\rRUN\rLIST\r"
  "10 GOTO 10\r\nRUN\r\nBreak in 10\r\nOk\r\nLIST\r\n10 GOTO 10\r\nOk\r\n" true
#guard transcript "10 END\rLIST\rLIST\r"
  "10 END\r\nLIST\r\nBreak\r\nOk\r\nLIST\r\n10 END\r\nOk\r\n" true

-- A silent loop consumes one step per GOTO. Exhaustion leaves no prompt.
#guard check ((bytes "10 GOTO 10\rRUN\r").filterMap Terminal.key?) 35
  (startup ++ bytes "10 GOTO 10\r\nRUN\r\n") false

private def submit (transition : σ → Cycle σ) (start : σ) : Option σ := do
  let some (_, .next s) := replay (transition start) [] | none
  let mut state := s
  for key in [a, b, Key.backspace, c, Key.enter] do
    let some (_, .next t) := replay (transition state) [key] | none
    state := t
  return state

-- Inspect both representations before the next prompt discards the line.
#guard (submit cycle boot).any fun
  | .input editor _ => editor == ⟨.ready, [65, 67]⟩
  | _ => false
#guard (submit AArch64.cycle initial).any fun
  | .input t _ => AArch64.Input.PC.decode t.pc == .ready && t.data.regs.X19 == 0x602 &&
      Mem.loadBytes t.data.dmem 0x600 2 == some [65, 67]
  | _ => false

-- A broken machine cannot turn a failed store into a successful echo.
private def detectsBadBuffer : Bool := Id.run do
  let some (_, .next (.input s w)) := replay (AArch64.cycle initial) [] | return false
  let some ([], .done (.error (.cpu _))) :=
    replay (AArch64.cycle (.input { s with data.dmem := ∅ } w)) [a] | return false
  return true

#guard detectsBadBuffer
#guard (AArch64.submitted { AArch64.Input.initial with data.regs.X19 := 0x700 }).isNone
#guard (AArch64.submitted { AArch64.Input.initial with
  data.regs.X19 := 0x601, data.dmem := ∅ }).isNone

example : Agree (Model.session Model.boot).run (runKraken initial).run :=
  AArch64.model_boot_correct

end GWBasic.Session.Tests
