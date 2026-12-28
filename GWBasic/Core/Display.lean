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

/-- Map terminal function keys to their default GW-BASIC keystrokes.
F1 leaves the cursor after LIST and a space. F2 includes Enter. -/
def shortcut : String → String
  | "OP" | "[11~" | "[[A" => "LIST "
  | "OQ" | "[12~" | "[[B" => "RUN\r"
  | _ => ""

/-- The reverse-video key captions occupy the last row in eight-column
cells. Fit as many complete captions as the terminal can display. -/
def keyBar (columns : Nat) : String :=
  let captions := ["LIST ", "RUN←", "LOAD\"", "SAVE\"", "CONT←", ",\"LPT1", "TRON←",
                   "TROFF←", "KEY ", "SCREEN"]
  String.join <| ((captions.take (columns / 8)).zipIdx 1).map fun (text, i) =>
    let gap := String.ofList (List.replicate (6 - text.length) ' ')
    s!" {i % 10}\x1b[7m{text}\x1b[27m{gap}"

/-- Reserve the last row outside the scrolling region. Redraw it on CLS
and return the cursor to the first cell of the text area. -/
def clearSequence (rows columns : Nat) : String :=
  let erase := "\x1b[?25l\x1b[0;37;40m\x1b[2J\x1b[H"
  let bar := if rows ≥ 5 && columns ≥ 8 then
    s!"\x1b[1;{rows - 1}r\x1b[{rows};1H{keyBar columns}\x1b[H"
    else ""
  erase ++ bar ++ "\x1b[?25h"

end GWBasic.Core.Terminal
