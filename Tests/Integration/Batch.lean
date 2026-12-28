import GWBasic.Spec.Batch
import GWBasic.AArch64.Batch
import Tests.AArch64.BadPrint

namespace GWBasic.Tests

open GWBasic.Core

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
  return [Batch.run Spec.batch rows, Batch.run AArch64.batch rows].all fun p =>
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
  let .ok image := AArch64.Machine.indexCode badPrintCode | return false
  let broken := { AArch64.batch with
    step := AArch64.advance (AArch64.Machine.transition .file image)
      (fun _ s => s) (fun _ s => s) (fun s => { s with pc := AArch64.offset 1 }) AArch64.fileSlice none }
  let rows := ["10 PRINT 42".toUTF8.data.toList]
  let spec := transcript ((Batch.run Spec.batch rows).run 1)
  let machine := transcript ((Batch.run broken rows).run 1)
  return spec == some (" 42 \r\n".toUTF8.data.toList, [.integer], 1, true) &&
    machine == some (" 53 \r\n".toUTF8.data.toList, [.integer], 1, true)

#guard wrongPrint

end GWBasic.Tests
