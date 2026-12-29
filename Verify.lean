import GWBasic.Core.Display
import GWBasic.Proofs.Correctness

open GWBasic.Core GWBasic.Proofs GWBasic.Proofs.Validation

private def usage := "Usage: lake exe verify [--session] FILE [SEARCH_DEPTH]"

/-- A successful decision carries a proof at the type of the current
input. Only the decision survives compilation. -/
private def certify {claim : Prop} {test : Bool} (sound : test = true → claim) :
    Option (PLift claim) :=
  if h : test = true then some ⟨sound h⟩ else none

private def checkSource (script : Bool) (source : String) (limit : Nat) : Except String Bool := do
  if script then
    let keys ← source.crlfToLf.toUTF8.data.toList.mapM fun byte =>
      match Terminal.key? byte with
      | some key => pure key
      | none => throw s!"Unsupported session byte {byte}"
    return (certify (session_correct (keys := keys) (limit := limit))).isSome
  let rows ← Batch.read source
  return (certify (file_correct (rows := rows) (limit := limit))).isSome

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then IO.println usage; return 0
  let (script, args) := if args.head? == some "--session" then (true, args.tail) else (false, args)
  let some (file, limit) := (match args with
    | [file] => some (file, 1000)
    | [file, depth] => depth.toNat?.map (file, ·)
    | _ => none)
    | IO.eprintln usage; return 2
  try
    let src ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
    if ← IO.ofExcept (checkSource script src limit) then
      let input := if script then "this key sequence" else "this listing"
      IO.println s!"Lean and Kraken agree for {input} at every observation depth and for all break replies."
      return 0
    IO.eprintln s!"Agreement unverified. A transition differed or the search reached depth {limit}."
    return 1
  catch err =>
    IO.eprintln err
    return 1
