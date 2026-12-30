import GWBasic.Proofs.Interactive.Diagnostic

/-! Composition of the editor, input memory, and line reader with
the language interpreter. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Reader (Classified)

/-- The token list was produced by the independent source tokenizer
from a body that fits in the editor. -/
def Source (body : Spec.Code) : Prop :=
  ∃ xs : List UInt8, LineOK xs ∧ body = Spec.Tokenizer.scan (Reader.chars xs)

/-- Both interpreters return to editing with the same output bytes
and the stored program and variables unchanged. -/
def Returned (w : Spec.Workspace) (line : List UInt8) (run : Cycle Model.State) : Prop :=
  ∃ (msg : List UInt8) (t : CPU.State), Stored w t ∧
    Spec.Session.execute (Spec.submit { work := w } line) =
      output msg (.pure (.next (.input ⟨.editing, []⟩ w))) ∧
    run = output msg (.pure (.next (.input ⟨.editing, []⟩ t)))

/-- The suffix passed to the tokenizer is exactly the source selected
by the specification. None denotes direct mode. -/
structure Scanner (w : Spec.Workspace) (line : List UInt8) (reserved : List String := [])
    (minimum : Nat := Reader.available) where
  number : Option Nat
  text : List UInt8
  state : CPU.State
  gas : Nat
  work : Prepared w line state (number.getD 65535)
  bound : ∀ n, number = some n → n ≤ 65529
  suffix : text <:+ line
  cursor : state.get .X4 = Reader.pos line text
  enough : minimum ≤ gas
  input : Spec.parseInput line reserved =
    Spec.Tokenizer.input (fun ts => number.elim (.direct ts) (fun n => .edit ⟨n, ts, Spec.Tokenizer.listing (Reader.chars text) reserved⟩))
      (Reader.chars text) reserved

def Scanner.run {w line} (sc : Scanner w line) := exec sc.gas pc%L.directInput sc.state

def Submitted (w : Spec.Workspace) (line : List UInt8) (run : Cycle Model.State) : Prop :=
  Returned w line run ∨ ∃ sc : Scanner w line, run = sc.run

private theorem classified {w line run} (h : Classified w line (Spec.parseInput line) run) :
    Submitted w line run := by
  generalize input : Spec.parseInput line = x at h
  cases h with
  | @direct s g text work sub cursor enough =>
    exact .inr ⟨⟨none, text, s, g, work, by simp, sub, cursor, enough, input⟩, rfl⟩
  | @numbered s g text n work bound sub cursor enough =>
    exact .inr ⟨⟨some n, text, s, g, work, by simpa using bound, sub, cursor, enough, input⟩, rfl⟩
  | invalid work enough =>
    obtain ⟨t, saved, out⟩ := Diagnostic.rejected work.toContext
      (Nat.le_trans (show 78 ≤ Reader.available by decide) enough)
    refine .inl ⟨"Syntax error\r\nOk\r\n".toUTF8.data.toList, t, saved, ?_, out⟩
    simp only [Spec.Session.execute, Spec.Session.executeWith, Spec.submit, Spec.step, input]
    rfl

theorem submit {w m line} (work : Stored w m) (ok : LineOK line) :
    Submitted w line (Model.execute none (CPU.submit m line)) := by
  obtain ⟨i, rest, parts, first⟩ := split_input line
  cases rest with
  | nil =>
    rw [List.append_nil] at parts
    subst line
    obtain ⟨source, t, kept, done⟩ := blank work ok
    exact .inl ⟨[], t, kept, source, done⟩
  | cons b rest =>
    have nz : b ≠ 0 := by
      have hb := ok.printable b (by simp [parts])
      intro zero
      subst b
      exact absurd hb.1 (by decide)
    obtain ⟨t, g, ready, cursor, value, enough, run⟩ := scan work ok parts first
    rw [run, ite_eq_right (show (b :: rest).headD 0 ≠ 0 from nz)]
    exact classified (Reader.classify ok parts first ready cursor value enough)

/-- Transfer the complete input classification to the actual Kraken
machine. The machine can start at any represented prompt. -/
theorem submission_correct {w machine line} (work : Prompt w machine) (ok : LineOK line) :
    ∃ run, Submitted w line run ∧
      Matches AArch64.Represents run (AArch64.execute none (Machine.submit machine line)) := by
  obtain ⟨s, stored, rep⟩ := work
  exact ⟨_, submit stored ok, execute_spec none (rep.submit _)⟩

end GWBasic.Proofs.Interactive.Entry
