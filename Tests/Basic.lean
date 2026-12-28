import Tests.Basic.Tokenizer
import Tests.Basic.Parser
import GWBasic.Session.Spec
import GWBasic.Session.Batch

namespace GWBasic.Session.Basic.Tests

example : parseInput "10 ?42".toUTF8.data.toList =
    .edit ⟨10, [.keyword .print, .char '4', .char '2']⟩ := by rfl

private theorem direct42 : parseInput "?42".toUTF8.data.toList = .direct (tokenize "?42") := by rfl

private theorem parse42 : parseStatement (tokenize "?42") =
    .ok (.print [.number (.literal (Number.ofInt 42))], []) := by rfl

private theorem place42 : place 0 (Number.ofInt 42).text = (" 42 ", 4) := by rfl

example (w : Workspace) :
    step .terminal { work := w, pending := .submit "?42".toUTF8.data.toList } =
      emit " 42 \r\nOk\r\n" (accept w) := by
  simp only [step, direct42, execute, parse42, executeStatement, printItems,
    printItems.render, Expr.eval, place42]
  rfl

private def jump : Line := ⟨10, [.keyword .goTo, .char ' ', .char '1', .char '0']⟩

private def finish : Line := ⟨20, [.keyword .finish]⟩

-- Edits insert by line number and clear the previous variable environment.
example (vars : Values) :
    step .terminal { work := { lines := [finish], vars }
                     pending := .submit "10 GOTO 10".toUTF8.data.toList } =
      accept { lines := [jump, finish], current := 10 } := by rfl

private def silent (vars : Values) : State :=
  { work := { lines := [jump], vars }
    pending := .statement ⟨some 10, jump.body, []⟩ }

example (d : Device) (vars : Values) :
    step d (silent vars) = .impure .checkBreak fun stop =>
      .pure (.next (if stop then { silent vars with pending := .interrupted (some 10) }
        else silent vars)) := by
  apply congrArg (Freer.impure Effect.checkBreak)
  funext stop
  cases stop <;> rfl

private def printed (s : String) : Freer Effect (RunResult Result) :=
  s.toUTF8.data.toList.foldr (fun b t => .impure (.writeByte b) fun _ => t)
    (.pure (.done (.ok ())))

-- One statement costs one step. A break precedes execution of line 10.
example : (Batch.run Batch.lean ["10 PRINT 42".toUTF8.data.toList]).run 1 =
    .impure .checkBreak fun stop =>
      .impure .step fun _ =>
        if stop then .impure (.notice .diagnostic) fun _ => printed "Break in 10\r\n"
        else .impure (.notice .integer) fun _ => printed " 42 \r\n" := by
  apply congrArg (Freer.impure Effect.checkBreak)
  funext stop
  cases stop <;> rfl

end GWBasic.Session.Basic.Tests
