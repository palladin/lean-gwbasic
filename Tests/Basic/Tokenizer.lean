import GWBasic.Session.Basic.Tokenizer

namespace GWBasic.Session.Basic.Tests

-- A complete word becomes a keyword. A longer name keeps its letters.
example : tokenize "?a" = [.keyword .print, .char 'A'] := by rfl
example : tokenize "printa" = "PRINTA".toList.map Token.char := by rfl
example : tokenize "GO TO 30" = tokenize "GOTO 30" := by rfl
example : tokenize "GO TO30" = "GO TO30".toList.map Token.char := by rfl

-- Quoting, DATA and comments suppress keyword recognition and case folding.
example : expand (tokenize "?\"a:?\":rem Hi ?") = "PRINT\"a:?\":REM Hi ?" := by rfl
example : expand (tokenize "data \"a:b\",x:?x") = "DATA \"a:b\",x:PRINT X" := by rfl
example : expand (tokenize "?1'keep ?a") = "PRINT 1'keep ?a" := by rfl

-- LIST expands normalized numeric spellings.
example : expand (tokenize "?&h000a;3.40;3.000") = "PRINT &HA;3.4;3!" := by rfl

-- Classify a numbered line before looking at statement syntax.
example : parseInput "1 0 let a=".toUTF8.data.toList = .edit ⟨10, tokenize "LET A="⟩ := by rfl
example : parseInput "65530 ?1".toUTF8.data.toList = .invalid := by rfl

end GWBasic.Session.Basic.Tests
