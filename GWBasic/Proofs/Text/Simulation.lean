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

section
open Statement

/-- Each case covers both ways to reach the selected handler. -/
private structure HandlerCases (op : Handler) : Prop where
  direct : ∀ {w env packed} (cmd : Direct w env packed),
    handler (body cmd.row) = op → Matches (Related Answered) cmd.spec cmd.run
  stored : ∀ {w env packed} (cmd : Control.Running w env packed),
    handler (body cmd.row) = op → Matches (Related Answered) cmd.spec cmd.run

private theorem exit_cases (k : Exit) : HandlerCases k.entry :=
  ⟨Exit.correct k, fun cmd eq => Control.Exit.correct k cmd eq Control.Repair.correction⟩

private theorem handler_cases (op : Handler) : HandlerCases op := by
  have repair : Control.Correction Answered := Control.Repair.correction
  cases op with
  | endLine => exact ⟨fun cmd eq => (endLine_correct cmd eq).matches, Control.endLine_correct⟩
  | data => exact ⟨Data.correct, Control.data_correct⟩
  | goTo => exact ⟨Control.GoTo.correct, fun cmd eq => Control.GoTo.stored cmd eq repair⟩
  | returnSub => exact ⟨Control.Stack.directReturn, Control.Stack.storedReturn⟩
  | goSub => exact ⟨Control.Stack.directSub, Control.Stack.storedSub⟩
  | cls =>
    have value : Screen.Cls.Value Answered := Screen.Cls.value repair Expression.correct
    exact ⟨Screen.Cls.direct value, Screen.Cls.stored value⟩
  | screen => exact ⟨Terminal.direct, Terminal.storedCommand⟩
  | lineInput => exact ⟨LineInput.direct (fun a => .inl a), LineInput.stored (fun a => .inl a)⟩
  | input => exact ⟨NumericInput.direct (fun a => .inr a), NumericInput.stored (fun a => .inr a)⟩
  | key => exact ⟨Screen.direct repair, Screen.stored repair⟩
  | dim => exact ⟨Dimension.direct, Dimension.stored⟩
  | letVar => exact ⟨Assignment.directLet, Assignment.storedLet⟩
  | assignment => exact ⟨Assignment.direct, Assignment.storedImplicit⟩
  | poke => exact ⟨Poke.direct, Poke.stored⟩
  | branch => exact ⟨Conditional.direct, Conditional.stored⟩
  | segment => exact ⟨Segment.direct, Segment.stored⟩
  | doubles => exact ⟨Defaults.direct repair, Defaults.stored repair⟩
  | nextLoop => exact ⟨Loop.directNext, Loop.storedNext⟩
  | list => exact ⟨Control.Bounds.direct, Control.Bounds.stored⟩
  | edit => exact ⟨Control.Editing.direct, Control.Editing.stored⟩
  | run =>
    have value : Control.Run.Value Answered := Control.Run.value repair Expression.correct
    exact ⟨Control.Run.direct repair value, Control.Run.stored repair value⟩
  | syntaxError => exact ⟨syntax_correct, Control.syntax_correct repair⟩
  | fileError => exact ⟨chain_correct, Control.chain_correct⟩
  | finish => exact exit_cases .finish
  | stop => exact exit_cases .stop
  | new => exact exit_cases .new
  | system => exact exit_cases .system
  | forLoop => exact ⟨Loop.directFor, Loop.storedFor⟩
  | print =>
    exact ⟨Print.direct Print.numbers Print.Using.formatted,
      Print.stored Print.numbers Print.Using.formatted⟩

theorem direct_matches {w env packed} (cmd : Direct w env packed) :
    Matches (Related Answered) cmd.spec cmd.run :=
  (handler_cases _).direct cmd rfl

theorem stored_matches {w env packed} (cmd : Control.Running w env packed) :
    Matches (Related Answered) cmd.spec cmd.run :=
  (handler_cases _).stored cmd rfl

end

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
