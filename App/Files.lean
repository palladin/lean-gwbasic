import GWBasic.Core.Effects

namespace GWBasic.Core.Terminal

/-- DOS text files can end at Ctrl-Z, even if the remaining bytes are
not text. The interpreter checks the numbered rows. -/
def loadText (path : String) : IO FileRead := do
  try
    let bytes ← IO.FS.readBinFile path
    let endPos := bytes.data.idxOf 26
    match String.fromUTF8? (bytes.extract 0 endPos) with
    | some text => return .text text
    | none => return .invalid
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .missing
    | _ => return .failed

/-- Create the temporary file exclusively in the destination directory.
Until the rename succeeds an existing listing stays untouched. -/
def saveText (path text : String) : IO Bool := do
  let tmp := path ++ ".tmp-" ++ toString (← IO.monoNanosNow)
  let file ← try IO.FS.Handle.mk tmp .writeNew catch _ => return false
  try
    file.write text.toUTF8
    file.flush
    IO.FS.rename tmp path
    return true
  catch _ =>
    try IO.FS.removeFile tmp catch _ => pure ()
    return false

end GWBasic.Core.Terminal
