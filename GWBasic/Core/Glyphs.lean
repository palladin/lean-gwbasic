module

@[expose] public section

namespace GWBasic.Core

/-- CP437 bytes 128–255. Expressions still count one byte per character.
Only screen output translates these cells to UTF-8. -/
def glyphs : String :=
  "ÇüéâäàåçêëèïîìÄÅÉæÆôöòûùÿÖÜ¢£¥₧ƒ" ++
  "áíóúñÑªº¿⌐¬½¼¡«»░▒▓│┤╡╢╖╕╣║╗╝╜╛┐" ++
  "└┴┬├─┼╞╟╚╔╩╦╠═╬╧╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀" ++
  "αßΓπΣσµτΦΘΩδ∞φε∩≡±≥≤⌠⌡÷≈°∙·√ⁿ²■ "

#guard glyphs.length == 128

def displayChar (c : Char) :=
  if c.toNat < 128 then c else glyphs.toList[c.toNat - 128]?.getD c

end GWBasic.Core
