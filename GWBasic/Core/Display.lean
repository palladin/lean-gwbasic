import GWBasic.Core.Effects

namespace GWBasic.Core.Terminal

/-- Decode individual input bytes after terminal shortcuts have expanded.
DEL is the Backspace code on many terminals. -/
def key? (b : UInt8) : Option Key :=
  if b == 3 || b == 4 then some .eof
  else if b == 8 || b == 127 then some .backspace
  else if b == 10 || b == 13 then some .enter
  else if h : 32 ≤ b.toNat ∧ b.toNat ≤ 126 then some (.text b h)
  else none

/-- F2 includes Enter. F3 and F4 leave the filename open for editing. -/
def shortcut : String → String
  | "OP" | "[11~" | "[[A" => "LIST "
  | "OQ" | "[12~" | "[[B" => "RUN\r"
  | "OR" | "[13~" | "[[C" => "LOAD\""
  | "OS" | "[14~" | "[[D" => "SAVE\""
  | _ => ""

/-- Each active key gets one complete eight-column cell. -/
def keyBar (columns : Nat) : String :=
  let keys := ["OP", "OQ", "OR", "OS"]
  String.join <| ((keys.take (columns / 8)).zipIdx 1).map fun (code, i) =>
    let caption := (shortcut code).replace "\r" "←"
    let gap := String.ofList (List.replicate (6 - caption.length) ' ')
    s!" {i}\x1b[7m{caption}\x1b[27m{gap}"

/-- Reserve the last row outside the scrolling region. Redraw it on CLS
and return the cursor to the first cell of the text area. -/
def clearSequence (rows columns : Nat) : String :=
  let erase := "\x1b[?25l\x1b[0;37;40m\x1b[2J\x1b[H"
  let bar := if rows ≥ 5 && columns ≥ 8 then
    s!"\x1b[1;{rows - 1}r\x1b[{rows};1H{keyBar columns}\x1b[H"
    else ""
  erase ++ bar ++ "\x1b[?25h"

end GWBasic.Core.Terminal
