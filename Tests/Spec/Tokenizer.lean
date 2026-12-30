import GWBasic.Spec.Tokenizer

namespace GWBasic.Spec.Tests

-- A complete word becomes a keyword. A longer name keeps its letters.
example : tokenize "?a" = [.keyword .print, .char 'A'] := by rfl
example : tokenize "printa" = "PRINTA".toList.map Token.char := by rfl
example : tokenize "GO TO 30" = tokenize "GOTO 30" := by rfl
example : tokenize "GO TO30" = "GO TO30".toList.map Token.char := by rfl

-- Quoting, DATA and comments suppress keyword recognition and case folding.
example : expand (tokenize "?\"a:?\":rem Hi ?") = "PRINT\"a:?\":REM Hi ?" := by rfl
example : expand (tokenize "data \"a:b\",x:?x") = "DATA \"a:b\",x:PRINT X" := by rfl
example : expand (tokenize "?1'keep ?a") = "PRINT 1'keep ?a" := by rfl

-- ELSE has an implicit separator in storage. LIST preserves explicit ones.
example : tokenize "ELSE 10" =
    [.char ':', .keyword .otherwise, .char ' ', .char '1', .char '0'] := by decide +kernel
example : expand (tokenize ":ELSE 10") = ":ELSE 10" := by decide +kernel
example : tokenize "THEN ?42" =
    [.keyword .thenDo, .char ' ', .keyword .print, .numeric (.integer 42)] := by decide +kernel

-- LIST expands normalized numeric spellings.
example : expand (tokenize "?&h000a;3.40;3.000") = "PRINT &HA;3.4;3!" := by
  decide +kernel

-- A percent ends the integer token even when another digit follows.
example : tokenize "32767%0" = [.numeric (.integer 32767), .numeric (.integer 0)] := by
  decide +kernel

-- Classify a numbered line before looking at statement syntax.
example : parseInput "1 0 let a=".toUTF8.data.toList = .edit ⟨10, tokenize "LET A=", none⟩ := by rfl
example : parseInput "65530 ?1".toUTF8.data.toList = .invalid := by rfl

end GWBasic.Spec.Tests
