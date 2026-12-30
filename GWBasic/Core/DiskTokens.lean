module

@[expose] public section

namespace GWBasic.Core

/-- On-disk IBM BASICA / GW-BASIC spellings. These byte values are
independent of the interpreter's internal representation. Two-byte
tokens are written prefix first. SPC includes its opening parenthesis. -/
def diskTokens : List (Nat × String) := [
  (0x81, "END"), (0x82, "FOR"), (0x83, "NEXT"), (0x84, "DATA"),
  (0x85, "INPUT"), (0x86, "DIM"), (0x88, "LET"), (0x89, "GOTO"),
  (0x8a, "RUN"), (0x8b, "IF"), (0x8d, "GOSUB"), (0x8e, "RETURN"),
  (0x8f, "REM"), (0x90, "STOP"), (0x91, "PRINT"), (0x93, "LIST"),
  (0x94, "NEW"), (0x95, "ON"), (0x97, "DEF"), (0x98, "POKE"),
  (0xa0, "WIDTH"), (0xa1, "ELSE"), (0xa6, "EDIT"), (0xaf, "DEFDBL"),
  (0xb0, "LINE"), (0xbf, "COLOR"), (0xc0, "CLS"), (0xc8, "SCREEN"),
  (0xc9, "KEY"), (0xca, "LOCATE"), (0xcc, "TO"), (0xcd, "THEN"),
  (0xcf, "STEP"), (0xd2, "SPC("), (0xd6, "STRING$"), (0xd7, "USING"),
  (0xdd, "OFF"), (0xde, "INKEY$"), (0xe6, ">"), (0xe7, "="),
  (0xe8, "<"), (0xe9, "+"), (0xea, "-"), (0xeb, "*"), (0xec, "/"),
  (0xed, "^"), (0xee, "AND"), (0xef, "OR"), (0xf3, "MOD"),
  (0xf4, "\\"), (0xfe83, "SYSTEM"), (0xfe8c, "CHAIN"), (0xff83, "MID$"),
  (0xff85, "INT"), (0xff92, "LEN"), (0xff93, "STR$"), (0xff94, "VAL"),
  (0xff95, "ASC"), (0xff96, "CHR$"), (0xff97, "PEEK"), (0xff9c, "CINT"),
  (0xff9d, "CSNG"), (0xff9e, "CDBL")]

#guard (diskTokens.map Prod.fst).Nodup

end GWBasic.Core
