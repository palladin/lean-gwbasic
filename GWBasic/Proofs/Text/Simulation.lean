import GWBasic.Proofs.Text.Control.Data
import GWBasic.Proofs.Text.Control.Exit
import GWBasic.Proofs.Text.Control.EndLine
import GWBasic.Proofs.Text.Control.Run
import GWBasic.Proofs.Text.Frames.ReturnCommand
import GWBasic.Proofs.Text.Frames.SubCommand
import GWBasic.Proofs.Text.Listing.Command
import GWBasic.Proofs.Text.Listing.Resume
import GWBasic.Proofs.Text.Screen.Key
import GWBasic.Proofs.Text.Terminal.Command
import GWBasic.Proofs.Text.Screen.Call
import GWBasic.Proofs.Text.Expression.File
import GWBasic.Proofs.Text.Expression.Correct
import GWBasic.Proofs.Text.Defaults.Command
import GWBasic.Proofs.Text.Segment.Command
import GWBasic.Proofs.Text.Conditional.Command
import GWBasic.Proofs.Text.Poke.Command
import GWBasic.Proofs.Text.Assignment.Command
import GWBasic.Proofs.Text.Dimension.Command
import GWBasic.Proofs.Text.Files.Command
import GWBasic.Proofs.Text.LineInput.Command
import GWBasic.Proofs.Text.NumericInput.Command
import GWBasic.Proofs.Text.NumericInput.Commit
import GWBasic.Proofs.Text.Loop.Next
import GWBasic.Proofs.Text.Loop.For
import GWBasic.Proofs.Text.Print.Command
import GWBasic.Proofs.Text.Print.Using.Command

/-! A prompt, a suspended input and a statement boundary share one
interactive simulation. Ordinary keyboard editing, command entry and
classification are independent of the statement invariants. -/

namespace GWBasic.Proofs.Text

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

/-- The first command has passed both input tests. The remaining part
of the cycle starts at PC 48, with eleven instructions already spent. -/
def afterEntry (t : MachineState) : Cycle State :=
  Console.cycle .terminal (Console.statementSlice - 11) (.running none (Entry.frame t.data.dmem 12))

def Remaining (line : List UInt8) : Prop :=
  Same (resume Spec.Session.runText
        (Spec.Session.transition .terminal {state := .input ⟨.ready, line⟩ {}}))
    (resume Console.runKraken
      (AArch64.ProgramFile.run (Console.submitFile Console.image) Console.workspace line
        (fun _ => afterEntry (Machine.submit Console.workspace line))))

/-- An exact reduction for the live interpreters. All future input,
breaks, INKEY$ and file replies are still quantified in Remaining. -/
theorem correct_iff_remaining : Correct ↔ ∀ line, LineOK line → Remaining line := by
  rw [correct_iff_submitted]
  apply forall_congr'
  intro line
  apply forall_congr'
  intro ok
  have sent := submit_transfers Console.workspace ok
  unfold Remaining afterEntry Submitted Spec.Session.runText Console.runKraken
  rw [Console.enter, ite_eq_left (workspace_zero 876 (by decide)),
    ← Entry.first_line .terminal line ok _ sent (Console.statementSlice - 11)]
  rfl

/-- Every suspended keyboard request is backed by a saved statement. -/
def Answered : Invariant :=
  fun ctx c m => LineInput.Arrival ctx c m ∨ NumericInput.Arrival ctx c m

theorem Answered.answers : Files.Answers Answered := by
  rintro s c m (line | numeric)
  · cases line
    exact ⟨_,_,_,rfl⟩
  · cases numeric
    exact ⟨_,_,_,rfl⟩

theorem Answered.execute {s c m} (active : Answered s c m) :
    Matches (Related Answered) (Spec.Session.transition .terminal s)
      (Console.cycle .terminal Console.statementSlice (.running c m)) := by
  cases active with
  | inl line => exact LineInput.correct line
  | inr numeric =>
    have enter : NumericInput.Enter Answered := NumericInput.enter (fun a => .inr a)
    exact NumericInput.correct enter (NumericInput.pass enter NumericInput.commit) numeric

open Statement in
theorem direct_matches {w env packed} (cmd : Direct w env packed) :
    Matches (Related Answered) cmd.spec cmd.run := by
  cases eq : handler (body cmd.row) with
  | endLine => exact (endLine_correct cmd eq).matches
  | data => exact Data.correct cmd eq
  | goTo => exact Control.GoTo.correct cmd eq
  | returnSub => exact Control.Stack.directReturn cmd eq
  | goSub => exact Control.Stack.directSub cmd eq
  | cls => exact Screen.Cls.direct (Screen.Cls.value Control.Repair.correction Expression.correct) cmd eq
  | screen => exact Terminal.direct cmd eq
  | lineInput => exact LineInput.direct (fun a => .inl a) cmd eq
  | input => exact NumericInput.direct (fun a => .inr a) cmd eq
  | key => exact Screen.direct Control.Repair.correction cmd eq
  | dim => exact Dimension.direct cmd eq
  | letVar => exact Assignment.directLet cmd eq
  | assignment => exact Assignment.direct cmd eq
  | poke => exact Poke.direct cmd eq
  | branch => exact Conditional.direct cmd eq
  | segment => exact Segment.direct cmd eq
  | doubles => exact Defaults.direct Control.Repair.correction cmd eq
  | nextLoop => exact Loop.directNext cmd eq
  | list => exact Control.Bounds.direct cmd eq
  | edit => exact Control.Editing.direct cmd eq
  | run => exact Control.Run.direct Control.Repair.correction (Control.Run.value Control.Repair.correction Expression.correct) cmd eq
  | syntaxError => exact syntax_correct cmd eq
  | fileError => exact chain_correct cmd eq
  | finish => exact Exit.correct .finish cmd eq
  | stop => exact Exit.correct .stop cmd eq
  | new => exact Exit.correct .new cmd eq
  | system => exact Exit.correct .system cmd eq
  | forLoop => exact Loop.directFor cmd eq
  | print => exact Print.direct Print.numbers Print.Using.formatted cmd eq

theorem stored_matches {w env packed} (cmd : Control.Running w env packed) :
    Matches (Related Answered) cmd.spec cmd.run := by
  cases eq : Statement.handler (Statement.body cmd.row) with
  | endLine => exact Control.endLine_correct cmd eq
  | goTo => exact Control.GoTo.stored cmd eq Control.Repair.correction
  | returnSub => exact Control.Stack.storedReturn cmd eq
  | goSub => exact Control.Stack.storedSub cmd eq
  | cls => exact Screen.Cls.stored (Screen.Cls.value Control.Repair.correction Expression.correct) cmd eq
  | screen => exact Terminal.storedCommand cmd eq
  | lineInput => exact LineInput.stored (fun a => .inl a) cmd eq
  | input => exact NumericInput.stored (fun a => .inr a) cmd eq
  | key => exact Screen.stored Control.Repair.correction cmd eq
  | dim => exact Dimension.stored cmd eq
  | letVar => exact Assignment.storedLet cmd eq
  | assignment => exact Assignment.storedImplicit cmd eq
  | poke => exact Poke.stored cmd eq
  | branch => exact Conditional.stored cmd eq
  | segment => exact Segment.stored cmd eq
  | doubles => exact Defaults.stored Control.Repair.correction cmd eq
  | nextLoop => exact Loop.storedNext cmd eq
  | list => exact Control.Bounds.stored cmd eq
  | edit => exact Control.Editing.stored cmd eq
  | run => exact Control.Run.stored Control.Repair.correction (Control.Run.value Control.Repair.correction Expression.correct) cmd eq
  | fileError => exact Control.chain_correct cmd eq
  | syntaxError => exact Control.syntax_correct Control.Repair.correction cmd eq
  | data => exact Control.data_correct cmd eq
  | finish => exact Control.Exit.correct .finish cmd eq Control.Repair.correction
  | stop => exact Control.Exit.correct .stop cmd eq Control.Repair.correction
  | new => exact Control.Exit.correct .new cmd eq Control.Repair.correction
  | system => exact Control.Exit.correct .system cmd eq Control.Repair.correction
  | forLoop => exact Loop.storedFor cmd eq
  | print => exact Print.stored Print.numbers Print.Using.formatted cmd eq

private theorem submit_matches {w env packed s m line}
    (ready : Ready packed s m) (saved : Saved w env packed s m) (ok : LineOK line) :
    Matches (Related Answered) (command w env line)
      (Console.cycle .terminal Console.statementSlice (.running none (Machine.submit m line))) := by
  generalize spec : command w env line = x
  generalize run : Console.cycle .terminal Console.statementSlice (.running none (Machine.submit m line)) = y
  have step := dispatch ready ok w env
  rw [spec, run] at step
  cases step with
  | selected c =>
    apply Interactive.Entry.output_match
    cases number : c.scanner.number with
    | none =>
      obtain ⟨cmd,src,dst⟩ := Statement.direct c number saved
      rw [src,dst]
      exact direct_matches cmd
    | some n => exact (numbered_correct saved c number).matches
  | prompt bytes next kept =>
    exact Interactive.Entry.output_match bytes (.next (.prompt next (.unchanged saved kept) LineOK.empty Reader.empty_editor))

theorem cycle_matches (s t) (related : Related Answered s t) :
    Matches (Related Answered) (Spec.Session.transition .terminal s)
      (Console.cycle .terminal Console.statementSlice t) := by
  cases related with
  | listing waiting => exact Control.Listing.correct waiting
  | program waiting =>
    cases waiting with
    | next line column frames =>
      obtain ⟨cmd,src,dst⟩ := line.resume column frames
      rw [src,dst]
      exact stored_matches cmd
    | stop live mode value small column => exact Control.break_correct live mode value small column
  | paused waiting =>
    cases waiting with
    | next place =>
      obtain ⟨cmd,src,dst⟩ := place.resume
      rw [src,dst]
      exact direct_matches cmd
    | stop saved work here => exact Control.directBreak saved work here
  | running active => exact Answered.execute active
  | @prompt w env packed s m e raw ready work ok rep =>
    by_cases active : e.phase = .ready
    · rcases e with ⟨phase, line⟩
      change phase = Spec.Keyboard.Phase.ready at active
      subst phase
      unfold Console.cycle
      rw [submit_eq Console.image image_ok m line rep]
      exact Files.matches_prompt ⟨Answered.answers, submit_matches⟩ ready work ok
    · exact editor_step (console_editor Console.image image_ok (.prompt w) {env} m) ok rep active
        (fun _ _ valid editor => .prompt ready work valid editor)
  | @editing w ctx e raw m ok rep pending submit =>
    by_cases active : e.phase = .ready
    · rcases e with ⟨phase, line⟩
      change phase = Spec.Keyboard.Phase.ready at active
      subst phase
      unfold Console.cycle
      rw [submit_eq Console.image image_ok m line rep, Console.enter, ite_eq_right pending]
      have execution := Answered.execute (submit line _ ok (submit_transfers m ok))
      rw [Console.cycle, Console.cycleWith] at execution
      exact execution
    · exact editor_step (console_editor Console.image image_ok w ctx m) ok rep active
        (fun _ _ valid editor => .editing valid editor pending submit)

/-- Equal fuel gives identical effect trees. Independent budgets at least
as large as the observation depth give complete, equal prefixes. -/
theorem interpreter_correspond (f g : Nat) :
    Correspond f g ((Spec.Session.runText {}).run f)
      ((AArch64.Console.runKraken AArch64.Console.initial).run g) :=
  loop_correspond cycle_matches
    (.prompt Ready.boot .boot LineOK.empty Keyboard.initial_represents) f g

/-- Agreement from boot for every keyboard, interrupt, poll and file reply,
including sessions that never terminate. -/
theorem interpreter_correct :
    Agree (Spec.Session.runText {}).run
      (AArch64.Console.runKraken AArch64.Console.initial).run :=
  agree_of_correspond interpreter_correspond

end GWBasic.Proofs.Text
