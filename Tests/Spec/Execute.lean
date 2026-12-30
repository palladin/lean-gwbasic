import GWBasic.Spec.Batch

namespace GWBasic.Spec.Tests

open GWBasic.Core

example : parseInput "10 ?42".toUTF8.data.toList =
    .edit ⟨10, [.keyword .print, .numeric (.integer 42)], none⟩ := by rfl

example : parseInput "?42".toUTF8.data.toList = .direct (tokenize "?42") := by rfl

example : parseStatement (tokenize "?42") =
    .ok (.print [.number (.literal (Value.integer 42))], []) := by cbv

example : place 0 (Value.integer 42).text = (" 42 ", 4) := by rfl

example (w : Workspace) :
    step .terminal { work := w, pending := .submit "?42".toUTF8.data.toList } =
      emit " 42 \r\nOk\r\n" (accept w) := by cbv

private def jump : Line := ⟨10, [.keyword .goTo, .char ' ', .char '1', .char '0'], none⟩

private def finish : Line := ⟨20, [.keyword .finish], none⟩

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
example : (Batch.run batch ["10 PRINT 42".toUTF8.data.toList]).run 1 =
    .impure .checkBreak fun stop =>
      .impure .step fun _ =>
        if stop then .impure (.notice .diagnostic) fun _ => printed "Break in 10\r\n"
        else .impure (.notice .integer) fun _ => printed " 42 \r\n" := by
  apply congrArg (Freer.impure Effect.checkBreak)
  funext stop
  cases stop
  · apply congrArg (Freer.impure Effect.step)
    funext reply
    cases reply
    cbv
  · rfl

end GWBasic.Spec.Tests
