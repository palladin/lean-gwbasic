module

import Kraken.AArch64.Parser
meta import GWBasic.AArch64.Interpreter.Keywords
public import GWBasic.AArch64.Interpreter.Code
public import GWBasic.AArch64.Interpreter.Names
public import GWBasic.AArch64.Interpreter.Strings
public import GWBasic.AArch64.Interpreter.Functions
public import GWBasic.AArch64.Interpreter.Console
public import GWBasic.AArch64.Interpreter.Display
public import GWBasic.AArch64.Interpreter.Using

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def textKeywords : List Keyword := [
  ⟨"KEY", 150, "keyCommand", "scanPlain"⟩,
  ⟨"OFF", 151, "syntax", "scanPlain"⟩,
  ⟨"ON", 152, "syntax", "scanPlain"⟩,
  ⟨"SCREEN", 153, "screenCommand", "scanPlain"⟩,
  ⟨"COLOR", 154, "screenCommand", "scanPlain"⟩,
  ⟨"WIDTH", 155, "screenCommand", "scanPlain"⟩,
  ⟨"LOCATE", 156, "screenCommand", "scanPlain"⟩,
  ⟨"DEF", 157, "defCommand", "scanPlain"⟩,
  ⟨"SEG", 158, "syntax", "scanPlain"⟩,
  ⟨"POKE", 159, "pokeCommand", "scanPlain"⟩,
  ⟨"DEFDBL", 160, "defineDouble", "scanPlain"⟩,
  ⟨"DIM", 162, "dimension", "scanPlain"⟩,
  ⟨"LINE", 163, "lineCommand", "scanPlain"⟩,
  ⟨"CHAIN", 164, "fileError", "scanPlain"⟩,
  ⟨"CHR", 200, "syntax", "scanPlain"⟩,
  ⟨"STRING", 201, "syntax", "scanPlain"⟩,
  ⟨"ASC", 202, "syntax", "scanPlain"⟩,
  ⟨"VAL", 203, "syntax", "scanPlain"⟩,
  ⟨"MID", 206, "syntax", "scanPlain"⟩,
  ⟨"STR", 208, "syntax", "scanPlain"⟩,
  ⟨"INKEY", 209, "syntax", "scanPlain"⟩,
  ⟨"SPC", 210, "syntax", "scanPlain"⟩,
  ⟨"INT", 211, "syntax", "scanPlain"⟩,
  ⟨"PEEK", 212, "syntax", "scanPlain"⟩,
  ⟨"LEN", 213, "syntax", "scanPlain"⟩,
  ⟨"USING", 215, "syntax", "scanPlain"⟩,
  ⟨"AND", 238, "syntax", "scanPlain"⟩,
  ⟨"OR", 239, "syntax", "scanPlain"⟩]

#guard ((keywords ++ textKeywords).map (·.token)).Nodup
#guard ((keywords ++ textKeywords).map (·.word)).Nodup

def textLanguage : Language := {
  extended := true
  words := textKeywords
  routines :=
    subscripts ++ names ++ allocate ++ storeName ++
    stringValues ++ stringOperators ++ functions ++ stringNumbers ++
    integerFunctions ++ integerPower ++ exponentiation ++ fractionalPower ++
    lineInput ++ guestMemory ++ screenControl ++ positionCursor ++
    display ++ usingCommand ++ renderField ++
    report "badSubscript" "Subscript out of range" ++
    report "duplicateName" "Duplicate Definition" ++
    report "longString" "String too long" ++
    report "badFileNumber" "Bad file number"
}

def textCode := mkInterpreter markers textLanguage
def nativeTextCode := mkInterpreter nativeDevices textLanguage

end GWBasic.AArch64.Interpreter
