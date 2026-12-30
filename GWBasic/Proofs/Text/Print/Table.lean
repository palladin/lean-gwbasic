import GWBasic.Proofs.Text.Print.Tree

/-! Each checked subtree starts at a named branch target or the fall-through address of its parent. -/

namespace GWBasic.Proofs.Text.Print

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000


private theorem part128_4 : Tree textpc%L.displayGlyph_32 128 4 :=
  glyph_tree L.displayGlyph_32 128 4

private theorem part144_4 : Tree textpc%L.glyph_144 144 4 :=
  glyph_tree L.glyph_144 144 4

private theorem part160_4 : Tree textpc%L.glyph_160_8 160 4 :=
  glyph_tree L.glyph_160_8 160 4

private theorem part176_4 : Tree textpc%L.glyph_176 176 4 :=
  glyph_tree L.glyph_176 176 4

private theorem part192_4 : Tree textpc%L.glyph_192_16 192 4 :=
  glyph_tree L.glyph_192_16 192 4

private theorem part208_4 : Tree textpc%L.glyph_208 208 4 :=
  glyph_tree L.glyph_208 208 4

private theorem part224_4 : Tree textpc%L.glyph_224_8 224 4 :=
  glyph_tree L.glyph_224_8 224 4

private theorem part240_4 : Tree textpc%L.glyph_240 240 4 :=
  glyph_tree L.glyph_240 240 4

private theorem part128_5 : Tree textpc%L.displayGlyph_24 128 5 :=
  glyph_join L.displayGlyph_24 128 4 part128_4 part144_4

private theorem part160_5 : Tree textpc%L.glyph_160 160 5 :=
  glyph_join L.glyph_160 160 4 part160_4 part176_4

private theorem part192_5 : Tree textpc%L.glyph_192_8 192 5 :=
  glyph_join L.glyph_192_8 192 4 part192_4 part208_4

private theorem part224_5 : Tree textpc%L.glyph_224 224 5 :=
  glyph_join L.glyph_224 224 4 part224_4 part240_4

private theorem part128_6 : Tree textpc%L.displayGlyph_16 128 6 :=
  glyph_join L.displayGlyph_16 128 5 part128_5 part160_5

private theorem part192_6 : Tree textpc%L.glyph_192 192 6 :=
  glyph_join L.glyph_192 192 5 part192_5 part224_5

theorem glyphTree : Tree textpc%L.displayGlyph_8 128 7 :=
  glyph_join L.displayGlyph_8 128 6 part128_6 part192_6

end GWBasic.Proofs.Text.Print
