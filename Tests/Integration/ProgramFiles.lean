import GWBasic.Core.Display
import GWBasic.Proofs.Text.Session

namespace GWBasic.Tests.ProgramFiles

open Core

private def parsed (text : String) (cmd : ProgramFile.Command) : Bool :=
  let line := text.toUTF8.data.toList
  Spec.Files.parse line == cmd && (AArch64.ProgramFile.parse line).toOption == some cmd

#guard parsed "  loaD  \"my dir/a.bas\"" (.load "my dir/a.bas")
#guard parsed "SAVE\"one name\" , a " (.save "one name")
#guard parsed "SAVE\"a file" (.save "a file")
#guard parsed "LOAD" .missing
#guard parsed "SAVE  " .missing
#guard parsed "LOAD \"\"" .badName
#guard parsed "SAVE \"a\",B" .syntax
#guard parsed "LOAD \"a\",R" .syntax
#guard parsed "10 SAVE \"data\"" .ordinary
#guard parsed "SAVED=1" .ordinary
#guard parsed ("load\"" ++ String.ofList (List.replicate 250 'x'))
  (.load (String.ofList (List.replicate 250 'x')))
#guard ProgramFile.path "here.foo/Bar" == "here.foo/Bar.BAS"
#guard ProgramFile.path "abc.txt" == "abc.txt"
#guard ProgramFile.path "dir/" == "dir/"

private inductive Request where
  | read (name : String) (reply : FileRead)
  | write (name source : String) (ok : Bool)

/-- Check the path and the exact bytes at every disk request. An
unexpected read or write fails the transcript. -/
private def replay (keys : List Key) (io : List Request) (screen : String) : Tree → Option String
  | .pure (.done (.ok ())) => if keys.isEmpty && io.isEmpty then some screen else none
  | .impure .readKey k => do replay keys.tail io screen (k (← keys.head?))
  | .impure .checkBreak k => replay keys io screen (k false)
  | .impure .step k | .impure .clearScreen k => replay keys io screen (k ())
  | .impure (.writeByte b) k => replay keys io (screen.push (Char.ofNat b.toNat)) (k ())
  | .impure (.loadText name) k => do
    let .read path reply :: more := io | none
    guard (name == path)
    replay keys more screen (k reply)
  | .impure (.saveText name text) k => do
    let .write path source ok :: more := io | none
    guard (name == path && text == source)
    replay keys more screen (k ok)
  | _ => none

private def check (script : String) (io : List Request) (output : String) : Bool :=
  let keys := (script ++ "SYSTEM\n").toUTF8.data.toList.filterMap Terminal.key?
  let result := fun (p : Execution) => replay keys io "" (p.run 512)
  let a := result (Spec.Session.runText {})
  let b := result (AArch64.Console.runKraken AArch64.Console.initial)
  a == b && a.any (·.endsWith (output ++ "SYSTEM\r\n"))

#guard check "20 ?2\n10 ?1\nA=5\nSAVE\"My File\",A\n?A\nLIST .\nNEW\nLOAD\"My File\nRUN\n"
  [.write "My File.BAS" "10 PRINT 1\r\n20 PRINT 2\r\n" true,
   .read "My File.BAS" (.text "10 PRINT 1\r\n20 PRINT 2\r\n")]
  "Ok\r\n?A\r\n 5 \r\nOk\r\nLIST .\r\n10 PRINT 1\r\nOk\r\nNEW\r\nOk\r\nLOAD\"My File\r\nOk\r\nRUN\r\n 1 \r\n 2 \r\nOk\r\n"

#guard check "10 ?8\nA=7\nLOAD \"dir.a/demo\"\nLIST\n?A\n"
  [.read "dir.a/demo.BAS" (.text "20\t?2\r10 ?9\n10 ?5\r\n20\n30 ?3\x1aDIRECT")]
  "Ok\r\nLIST\r\n10 PRINT 5\r\n30 PRINT 3\r\nOk\r\n?A\r\n 0 \r\nOk\r\n"

#guard check "10 ?1\nA=7\nLOAD\"bad.bas\"\nLIST\n?A\n"
  [.read "bad.bas" (.text "20 PRINT 2\n65535 X\n")]
  "Syntax error\r\nOk\r\nLIST\r\n10 PRINT 1\r\nOk\r\n?A\r\n 7 \r\nOk\r\n"

#guard check "10 ?7\nLOAD\"bad\"\nRUN\n"
  [.read "bad.BAS" (.text "20 ?1E99\n30\n")]
  "Undefined line number\r\nOk\r\nRUN\r\n 7 \r\nOk\r\n"
#guard check "LOAD\"warn\"\n" [.read "warn.BAS" (.text "10 ?1E99\n")] "LOAD\"warn\"\r\nOk\r\n"
#guard check "10 ?7\nLOAD\"bad\"\nRUN\n" [.read "bad.BAS" (.text "10 ?8\nRUN\n")]
  "Direct statement in file\r\nOk\r\nRUN\r\n 7 \r\nOk\r\n"
#guard check "LOAD\"bad\"\n" [.read "bad.BAS" (.text "10 ?1\x00X")] "Bad file mode\r\nOk\r\n"
#guard check "LOAD\"bad\"\n" [.read "bad.BAS" .missing] "File not found\r\nOk\r\n"
#guard check "LOAD\"bad\"\n" [.read "bad.BAS" .failed] "Disk I/O error\r\nOk\r\n"
#guard check "SAVE\"bad\"\n" [.write "bad.BAS" "" false] "Disk I/O error\r\nOk\r\n"
#guard check "10 PRINT 7\nLOAD\"empty\"\nSAVE\"new.txt\"\n"
  [.read "empty.BAS" (.text ""), .write "new.txt" "" true] "Ok\r\n"
#guard check "LINE INPUT S$\nSAVE\"no\"\n?S$\nINPUT A\nLOAD\"no\"\n2\n?A\n" []
  "SAVE\"no\"\r\nOk\r\nINPUT A\r\n? LOAD\"no\"\r\n?Redo from start\r\n? 2\r\nOk\r\n?A\r\n 2 \r\nOk\r\n"

-- The checker compares both SAVE replies and refuses to guess the
-- contents of an arbitrary LOAD request.
#guard Proofs.Text.checkSession ("10 ?1\nSAVE\"out\"\nSYSTEM\n".toUTF8.data.toList.filterMap Terminal.key?) 64
#guard !Proofs.Text.checkSession ("LOAD\"src\"\nSYSTEM\n".toUTF8.data.toList.filterMap Terminal.key?) 64

end GWBasic.Tests.ProgramFiles
