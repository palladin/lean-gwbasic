import GWBasic.Core.Display
import GWBasic.Proofs.Correctness
import GWBasic.Proofs.Script
import GWBasic.Proofs.Text.Session
import GWBasic.Spec.Disk

open GWBasic.Core GWBasic.Proofs GWBasic.Proofs.Validation

private def usage := String.intercalate "\n" [
  "lake exe verify --text-session KEYS [SEARCH_DEPTH]  Text mode, all breaks and INKEY$ replies",
  "lake exe verify --input KEYS FILE [SEARCH_DEPTH]    Text mode, fixed input, no breaks",
  "lake exe verify [--session] FILE [SEARCH_DEPTH]     Numeric core, all break replies"
]

/-- A successful decision carries a proof at the type of the current
input. Only the decision survives compilation. -/
private def certify {claim : Prop} {test : Bool} (sound : test = true → claim) :
    Option (PLift claim) :=
  if h : test = true then some ⟨sound h⟩ else none

private def readKeys (source : String) : Except String (List Key) :=
  source.crlfToLf.toUTF8.data.toList.mapM fun byte =>
    match Terminal.key? byte with
    | some key => pure key
    | none => throw s!"Unsupported session byte {byte}"

private def checkSource (script : Bool) (source : String) (limit : Nat) : Except String Bool := do
  if script then
    let keys ← readKeys source
    return (certify (session_correct (keys := keys) (limit := limit))).isSome
  let rows ← Batch.read source
  return (certify (file_correct (rows := rows) (limit := limit))).isSome

private def checkInput (keys file : String) (limit : Nat) : IO UInt32 := do
  let bytes ← if keys == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile keys
  let input : Script.Input := ⟨bytes.crlfToLf.toUTF8.data.toList, false⟩
  let source ← IO.ofExcept (GWBasic.Spec.Disk.read (← IO.FS.readBinFile file))
  let rows ← IO.ofExcept (Batch.read source)
  if (certify (Script.file_correct (i := input) (rows := rows) (n := limit))).isSome then
    IO.println "Lean and Kraken agree at every observation depth for this file and input with no breaks."
    return 0
  IO.eprintln s!"Agreement unverified. A transition differed, faulted or reached depth {limit}."
  return 1

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then IO.println usage; return 0
  if let "--input" :: keys :: file :: more := args then
    let some n := (match more with | [] => some 20000 | [n] => n.toNat? | _ => none)
      | IO.eprintln usage; return 2
    try return ← checkInput keys file n
    catch err => IO.eprintln err; return 1
  let textMode := args.head? == some "--text-session"
  let script := textMode || args.head? == some "--session"
  let args := if script then args.tail else args
  let some (file, limit) := (match args with
    | [file] => some (file, 1000)
    | [file, depth] => depth.toNat?.map (file, ·)
    | _ => none)
    | IO.eprintln usage; return 2
  try
    let src ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
    if textMode then
      let keys ← IO.ofExcept (readKeys src)
      if (certify (Text.session_correct (keys := keys) (limit := limit))).isSome then
        IO.println "Lean and Kraken agree from boot for these keys at every depth, for all break and INKEY$ replies."
        return 0
      if (certify (Text.counterexample (keys := keys) (stops := []) (polls := [])
          (n := limit) (reads := []) (writes := []))).isSome then
        IO.eprintln "A distinguishing prefix was found with no breaks and idle INKEY$ replies."
      else
        IO.eprintln s!"Agreement unverified. A branch differed, faulted or reached depth {limit}."
      return 1
    if ← IO.ofExcept (checkSource script src limit) then
      let input := if script then "this key sequence" else "this listing"
      IO.println s!"The Lean and Kraken numeric cores agree for {input} at every observation depth and for all break replies."
      return 0
    IO.eprintln s!"Agreement unverified. A transition differed or the search reached depth {limit}."
    return 1
  catch err =>
    IO.eprintln err
    return 1
