import GWBasic.Spec.Parser

namespace GWBasic.Spec.Tests

private def parse (s : String) := parseStatement (tokenize s)

-- Keep references symbolic until execution.
example : parse "LET B=-(a)" = .ok (.assign ⟨'B', .single⟩ (.negate (.variable ⟨'A', .single⟩)), []) := by cbv
example : parse "B=-(a)" = parse "LET B=-(a)" := by rfl
example : parse "LIST .-30" =
    .ok (.list { first := some .current, last := some (.number 30) }, []) := by rfl
example : parse "EDIT ." = .ok (.edit .current, []) := by rfl
example : parse "RUN 20" = .ok (.run (some 20), []) := by rfl

-- Parsing one statement leaves later syntax errors untouched.
example : parse "GOTO 30:LET A=" = .ok (.goTo 30, tokenize "LET A=") := by rfl
example : parse "LET A=" = .error .missing := by cbv
example : parse "END 1" = .error .syntaxError := by rfl
example : parse "CLS 1 2" = .ok (.cls (some (.literal (Value.integer 12))), []) := by cbv

-- A colon inside a string belongs to the string. Comments consume the line.
example : parse "?\"a:b\";A,:: CLS" =
    .ok (.print [.text "a:b", .semicolon, .number (.variable ⟨'A', .single⟩), .comma], tokenize "CLS") := by cbv
example : parse "DATA \"a:b\",c:END" = .ok (.skip, tokenize "END") := by rfl
example : parse "REM comment:BAD" = .ok (.skip, []) := by rfl
example : parse "?A'comment" =
    .ok (.print [.number (.variable ⟨'A', .single⟩)], tokenize "'comment") := by cbv

-- Subtraction associates to the left. Unary signs bind to one operand.
private def literal (n : Int16) := Expr.literal (.integer n)
example : parse "?10-3-2" = .ok (.print [.number
    (.binary .minus (.binary .minus (literal 10) (literal 3)) (literal 2))], []) := by cbv
example : parse "?10-(-3+2)" = .ok (.print [.number
    (.binary .minus (literal 10) (.binary .plus (.negate (literal 3)) (literal 2)))], []) := by cbv

-- The right side of a sum consumes a whole left-associated product.
example : parse "?2+3*-4*5" = .ok (.print [.number
    (.binary .plus (literal 2)
      (.binary .times (.binary .times (literal 3) (.negate (literal 4))) (literal 5)))], []) := by cbv
example : parse "?(2+3)*4" = .ok (.print [.number
    (.binary .times (.binary .plus (literal 2) (literal 3)) (literal 4))], []) := by cbv

-- The operators below cross all five levels of precedence.
example : parse "?1+12/2\\3 MOD 2 < = 4" =
    .ok (.print [.number (.binary (.test .le)
      (.binary .plus (literal 1)
        (.binary .modulo (.binary .quotient (.binary .divide (literal 12) (literal 2))
          (literal 3)) (literal 2))) (literal 4))], []) := by cbv

example : parse "INPUT A,B:PRINT A" =
    .ok (.input (tokenize "A,B"), tokenize "PRINT A") := by cbv
example : parse "IF A THEN ?1:?2 ELSE ?3" =
    .ok (.branch (tokenize "A THEN ?1:?2 ELSE ?3"), []) := by cbv

-- The failure is attached to the item that caused it.
example : parse "?\"ok\";1+" =
    .ok (.print [.text "ok", .semicolon, .invalid .missing], []) := by cbv

end GWBasic.Spec.Tests
