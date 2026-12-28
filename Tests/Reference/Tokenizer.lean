import Reference.Language.Tokenizer

namespace GWBasic.Reference.Tests

private def tokens (text : String) : Option (List Token) := do
  let [line] ← (tokenizeListing text).toOption | none
  return line.tokens.map (·.token)

-- Line edits happen before statement parsing. Preserve the final source locations.
#guard (tokenizeListing "20 END\r\n10 PRINT 0\r\n10?1\r\n20\r\n").toOption ==
  some [⟨3, 10, [⟨3, .keyword "PRINT"⟩, ⟨4, .decimal "1"⟩]⟩]
#guard (tokenizeListing "0 END\r65529 END\x1a\nBAD").toOption.map
  (·.map SourceLine.number) == some [0, 65529]
#guard tokens "10 PRINT 1\x00:PRINT 2" == some [.keyword "PRINT", .decimal "1"]
#guard !(tokenizeListing "10").isOk
#guard !(tokenizeListing "A=1").isOk
#guard (tokenizeListing ("10 REM " ++ String.ofList (List.replicate 248 'x'))).isOk
#guard !(tokenizeListing ("10 REM " ++ String.ofList (List.replicate 249 'x'))).isOk

-- Telling keywords apart from names depends on the characters that follow.
#guard tokens "10PRINT42=7:?print42" == some [
  .name "PRINT42" none, .symbol '=', .decimal "7", .symbol ':',
  .keyword "PRINT", .name "PRINT42" none]
#guard tokens "10 a%;AB.2!;a#;a$" == some [
  .name "A" (some .integer), .symbol ';', .name "AB.2" (some .single), .symbol ';',
  .name "A" (some .double), .symbol ';', .name "A" (some .string)]
#guard tokens "10 ? ABCDEFGHIJ0123456789abcdefghij0123456789extra%" ==
  some [.keyword "PRINT", .name "ABCDEFGHIJ0123456789ABCDEFGHIJ0123456789" (some .integer)]
#guard tokens "10 ? FNx(1);LEFT$(A$,2)" == some [
  .keyword "PRINT", .keyword "FN", .name "X" none, .symbol '(', .decimal "1", .symbol ')',
  .symbol ';', .keyword "LEFT$", .symbol '(', .name "A" (some .string), .symbol ',',
  .decimal "2", .symbol ')']
#guard tokens "10 ? -32768;1.25e-2;2d+4;3!;4#;5%" == some [
  .keyword "PRINT", .symbol '-', .decimal "32768", .symbol ';', .decimal "1.25E-2",
  .symbol ';', .decimal "2D+4", .symbol ';', .decimal "3!", .symbol ';',
  .decimal "4#", .symbol ';', .decimal "5"]
#guard tokens "10 PRINT &h8000;&HFFFF;&O177777;&17" == some [
  .keyword "PRINT", .hex (-32768), .symbol ';', .hex (-1), .symbol ';',
  .octal (-1), .symbol ';', .octal 15]
#guard !(tokenizeListing "10 PRINT &H10000").isOk
#guard !(tokenizeListing "10 PRINT &200000").isOk
#guard tokens "10 IF A=1 THEN 20 ELSE 30" == some [
  .keyword "IF", .name "A" none, .symbol '=', .decimal "1", .keyword "THEN",
  .target 20, .keyword "ELSE", .target 30]
#guard tokens "10 GO TO 65530" == some [.keyword "GOTO", .target 6553, .target 0]
#guard tokens "10 GOTO20" == some [.name "GOTO20" none]
#guard tokens "10 ON X GO SUB 20,30:PRINT 4" == some [
  .keyword "ON", .name "X" none, .keyword "GOSUB", .target 20, .symbol ',', .target 30,
  .symbol ':', .keyword "PRINT", .decimal "4"]
#guard tokens "10 IF ERL=20 THEN RESUME 40" == some [
  .keyword "IF", .keyword "ERL", .symbol '=', .target 20,
  .keyword "THEN", .keyword "RESUME", .target 40]
#guard tokens "10 LIST 10-30" ==
  some [.keyword "LIST", .target 10, .symbol '-', .target 30]

-- Colons and keywords inside literal text and comments stay inert.
#guard tokens "10 ?\"a:b\" ' note:PRINT 2" == some [
  .keyword "PRINT", .quoted "a:b", .symbol ':', .comment " note:PRINT 2"]
#guard tokens "10 ?\"unclosed" == some [.keyword "PRINT", .quoted "unclosed"]
#guard tokens "10 data 1,\"x:y\":Rem ?2" ==
  some [.data " 1,\"x:y\"", .symbol ':', .comment " ?2"]

-- The notes also cover features that only the tokenizer can handle so far.
private def documentedPrograms : List String :=
  let notes := (include_str "../../docs/GW-BASIC.md").crlfToLf
  ((notes.splitOn "\n```basic\n").drop 1).filterMap fun block => do
    let source :: _ :: _ := block.splitOn "\n```" | none
    return source

#guard documentedPrograms.length == 42
#guard documentedPrograms.all fun source =>
  match tokenizeListing source with
  | .ok (_ :: _) => true
  | _ => false

end GWBasic.Reference.Tests
