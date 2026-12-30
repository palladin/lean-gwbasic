import GWBasic.Spec.Store
import GWBasic.Spec.Tokenizer

namespace GWBasic.Spec

def identifier (xs : Code) : String × Code :=
  let chars := xs.takeWhile fun
    | .char c => wordChar c
    | _ => false
  (expand chars, xs.drop chars.length)

/-- These words are reserved before a type suffix is read. A function
name without its arguments cannot fall back to a zero-valued variable. -/
def textKeywords : List String :=
  ["KEY", "OFF", "ON", "SCREEN", "COLOR", "WIDTH", "LOCATE", "DEF", "SEG",
   "POKE", "DEFDBL", "DIM", "LINE", "CHAIN", "CHR", "STRING", "ASC", "VAL",
   "MID", "STR", "INKEY", "SPC", "INT", "PEEK", "LEN", "USING", "AND", "OR"]

/-- The high-level parser keeps text-mode words spelled out. Each such
word occupies one token in program memory. Quoted text, comments, DATA
fields and radix digits keep their literal bytes. -/
def textSize (body : Code) : Nat := Id.run do
  let mut count := 0
  let mut xs := body
  let mut quoted := false
  let mut data := false
  for _ in [:body.length] do
    let token :: rest := xs | break
    xs := rest
    count := count + token.size
    if token == .char '"' then
      quoted := !quoted
      continue
    if quoted then continue
    if token == .char ':' then data := false
    if data then continue
    match token with
    | .keyword .rem | .char '\'' => return count + rest.length
    | .keyword .data => data := true
    | .hex | .octal =>
      let digits := rest.takeWhile fun
        | .char c => Tokenizer.radixDigit token c
        | _ => false
      count := count + digits.length
      xs := rest.drop digits.length
    | .char c =>
      if c.isAlpha then
        let (word, more) := identifier (token :: rest)
        unless textKeywords.contains word do count := count + word.length - 1
        xs := more
    | _ => pure ()
  return count

def textUsed (lines : List Line) : Nat :=
  lines.foldl (fun n line => n + 3 + textSize line.body) 0

end GWBasic.Spec
