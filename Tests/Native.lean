import Tests.BadPrint
import GWBasic.Session.BatchCorrectness
import GWBasic.Session.Native.Assembly

namespace GWBasic.Session.Tests

-- Splicing the device handlers leaves the model editor intact.
private def editor := Kraken.AArch64.print AArch64.Input.nativeCode
#guard editor.contains "bl put_byte" && editor.contains "put_byte:\nb _put_byte"
#guard editor.contains "bl read_key" && editor.contains "read_key:\nb _read_key"
#guard editor.contains "clear_screen:\nb _clear_screen"
#guard (Kraken.AArch64.print AArch64.Input.code).contains "put_byte:\nret"

-- Splice at the device labels. No post-processing of the instruction stream.
private def command := Kraken.AArch64.print AArch64.Command.code
private def nativeCommand := Kraken.AArch64.print AArch64.Command.nativeCode
#guard (command.splitOn "device_put:").head? == (nativeCommand.splitOn "device_put:").head?
#guard command.contains "bl device_put" && command.contains "device_put:\nret"
#guard nativeCommand.contains "device_put:\nb host_put"
#guard nativeCommand.contains "device_tick:\nb host_tick"
#guard nativeCommand.contains "device_accept:\nb Laccept"
#guard nativeCommand.contains "device_close:\nb Lclose"
#guard Native.source.contains "_main:" && Native.source.contains "bl _write"
#guard Native.source.contains "bl _read" && Native.source.contains "bl _tcsetattr"
#guard Native.source.contains "_gwbasic:" && Native.source.contains "b Lsubmit"
#guard !(Native.source.contains "blr ") && !(Native.source.contains "\nnop\n")

-- The command code reserves X26 for native I/O, X18 for Darwin and X29 for frames.
#guard !command.contains "x26" && !command.contains "w26"
#guard !command.contains "x18" && !command.contains "x29"

-- A file is raw numbered text submitted to the scanner in edit order.
#guard (Batch.read "20 ?2\r\n10 ?1\r20\n\t\x1aBAD").toOption ==
  some (["20 ?2", "10 ?1", "20"].map (·.toUTF8.data.toList))
#guard !(Batch.read "10 END\nRUN").isOk
#guard !(Batch.read "10 ?\"é\"").isOk
#guard (Batch.read ("10 REM " ++ String.ofList (List.replicate 248 'x'))).isOk
#guard !(Batch.read ("10 REM " ++ String.ofList (List.replicate 249 'x'))).isOk

private def transcript : Tree → Option (List UInt8 × List Notice × Nat × Bool)
  | .pure (.done (.ok ())) => some ([], [], 0, true)
  | .pure .outOfFuel => some ([], [], 0, false)
  | .impure .checkBreak k => transcript (k false)
  | .impure .step k => do
    let (bs, tags, n, done) ← transcript (k ())
    return (bs, tags, n + 1, done)
  | .impure (.writeByte b) k => do
    let (bs, tags, n, done) ← transcript (k ())
    return (b :: bs, tags, n, done)
  | .impure (.notice tag) k => do
    let (bs, tags, n, done) ← transcript (k ())
    return (bs, tag :: tags, n, done)
  | .impure .clearScreen k => do
    let (bs, tags, n, done) ← transcript (k ())
    return (12 :: bs, tags, n, done)
  | _ => none

private def file (src : String) (fuel : Nat) (out : String) (tags : List Notice)
    (steps : Nat) (done := true) : Bool := Id.run do
  let .ok rows := Batch.read src | return false
  return [Batch.run Batch.lean rows, Batch.run Batch.kraken rows].all fun p =>
    transcript (p.run fuel) == some (out.toUTF8.data.toList, tags, steps, done)

#guard file "" 0 "" [] 0
#guard file "10 PRINT 42" 0 "" [] 0 false
#guard file "20 ?2\n10 ?1\n20 ?3\n10\n" 1 " 3 \r\n" [.integer] 1
#guard file "10 CLS:?\"Ok\":?\" 42 \":?\"Syntax error\"" 4
  "\x0cOk\r\n 42 \r\nSyntax error\r\n" [] 4
#guard file "10 ?\"v=\";7:END" 2 "v= 7 \r\n" [] 2
#guard file "10 ?1:BAD" 2 " 1 \r\nSyntax error in 10\r\n" [.integer, .diagnostic] 2
#guard file "10 :?1::?2:" 2 " 1 \r\n 2 \r\n" [.integer, .integer] 2
#guard file "10 GOTO 10" 3 "" [] 3 false
#guard file "10 LIST\n20 END" 1 "10 LIST\r\n20 END\r\n" [] 1

-- A one-instruction defect in a private copy of the quotation. Changing
-- the ASCII offset by one turns the printed digits of 42 into 53.
private def wrongPrint : Bool := Id.run do
  let .ok image := Engine.Machine.indexCode badPrintCode | return false
  let broken := { Batch.kraken with
    step := Engine.advance (Engine.Machine.transition .file image)
      (fun _ s => s) (fun _ s => s) (fun s => { s with pc := Engine.offset 1 }) Batch.slice none }
  let rows := ["10 PRINT 42".toUTF8.data.toList]
  let spec := transcript ((Batch.run Batch.lean rows).run 1)
  let machine := transcript ((Batch.run broken rows).run 1)
  return spec == some (" 42 \r\n".toUTF8.data.toList, [.integer], 1, true) &&
    machine == some (" 53 \r\n".toUTF8.data.toList, [.integer], 1, true)

#guard wrongPrint

example (rows : Batch.Rows) :
    Agree (Batch.run Batch.model rows).run (Batch.run Batch.kraken rows).run :=
  Batch.model_file_correct rows

end GWBasic.Session.Tests
