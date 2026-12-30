import GWBasic.Proofs.Text.Prompt

namespace GWBasic.Proofs.Text.Reader

open Core AArch64 Interactive
open Interactive.Entry (located Prepared)
open Kraken.AArch64 (MachineState XReg)
open Interactive.Entry.Extended
open Interactive.Entry.Extended.Reader (available edit pos chars Classified classify)

/-- The PC distinguishes acceptance, a syntax error and the start of
tokenization. X4 and X7 identify the exact suffix and optional line number. -/
inductive Destination (w : Spec.Workspace) (line : List UInt8) :
    Spec.Input → Int64 → CPU.State → Prop where
  | blank {s} (work : Prepared w line s) :
      Destination w line .blank textpc%L.accept s
  | invalid {s} (work : Prepared w line s) :
      Destination w line .invalid textpc%L.syntax s
  | direct {s text} (work : Prepared w line s) (sub : text <:+ line)
      (cursor : s.get .X4 = pos line text) :
      Destination w line (Spec.Tokenizer.input .direct (chars text) Spec.textKeywords) textpc%L.directInput s
  | numbered {s text n} (work : Prepared w line s n) (bound : n ≤ 65529)
      (sub : text <:+ line) (cursor : s.get .X4 = pos line text) :
      Destination w line (edit n text) textpc%L.directInput s

private def Arrives (w : Spec.Workspace) (line : List UInt8) (input : Spec.Input)
    (run : Block.Trace) : Prop :=
  ∃ pc g s, Destination w line input pc s ∧ available ≤ g ∧ run = Block.stop g (located pc s)

private theorem arrives {w line input run} (h : Classified w line input run) :
    Arrives w line input run := by
  cases h with
  | direct work sub cursor enough =>
    exact ⟨_, _, _, .direct work sub cursor, enough, exit (by decide +kernel) ..⟩
  | numbered work bound sub cursor enough =>
    exact ⟨_, _, _, .numbered work bound sub cursor, enough, exit (by decide +kernel) ..⟩
  | invalid work enough =>
    exact ⟨_, _, _, .invalid work, enough, exit (by decide +kernel) ..⟩

private theorem read {w line m} (ok : LineOK line) (work : Stored w m)
    (input : bytesAt m 0 (line ++ [0])) :
    Arrives w line (Spec.parseInput line Spec.textKeywords) (exec (Console.statementSlice - 11) textpc%L.submitLine_40 m) := by
  obtain ⟨i, rest, parts, first⟩ := Interactive.Entry.split_input line
  obtain ⟨t, g, ready, cursor, value, enough, run⟩ := scan work ok input parts first
  rw [run]
  cases rest with
  | nil =>
    rw [List.append_nil] at parts
    subst line
    have blank : Spec.parseInput (List.replicate i 32) Spec.textKeywords = .blank := by simp [Spec.parseInput]
    rw [blank, ite_eq_left (show ([] : List UInt8).headD 0 = 0 from rfl)]
    refine ⟨_, g, _, .blank ready, ?_, exit (by decide +kernel) ..⟩
    have bound := ok.bound
    rw [List.length_replicate] at bound
    unfold capacity at bound
    unfold Console.statementSlice at enough
    unfold available Interactive.Entry.Extended.Reader.quota Console.statementSlice capacity
    omega
  | cons b rest =>
    have nz : b ≠ 0 := by
      have hb := ok.printable b (by simp [parts])
      intro zero
      subst b
      exact absurd hb.1 (by decide)
    rw [ite_eq_right (show (b :: rest).headD 0 ≠ 0 from nz)]
    exact arrives (classify ok parts first ready cursor value enough)

structure Result (s : CPU.State) (m : MachineState) (pc : Int64) (v : CPU.State)
    (u : MachineState) (sp : Nat := 262144) : Prop where
  rep : Block.Represents (located pc v) u
  base : u.data.regs.X26 = 65536
  stack : u.data.regs.SP = UInt64.ofNat sp
  slot : Mem.loadBytes u.data.dmem 65936 8 = some ((262144 : Word).toBytes 8)
  memory : Preserved s m v u

/-- Transfer classification to the loaded text image at any prompt.
The result includes the exact remaining budget and the unmodified
storage, variable table, and device state. -/
theorem read_prompt {w s m line t} (start : Ready w s m) (ok : LineOK line)
    (sent : Transferred m line t) :
    ∃ pc g v u, Destination w line (Spec.parseInput line Spec.textKeywords) pc v ∧ available ≤ g ∧
      Result s m pc v u ∧ Console.cycle .terminal Console.statementSlice (.running none t) =
        Console.cycle .terminal g (.running none u) := by
  let a := Ready.reset (CPU.submit s line)
  have stored : Stored w a := Ready.stored_reset (start.stored.submit ok)
  obtain ⟨pc, g, v, dest, enough, path⟩ :=
    read ok stored ((input_bytes line ok s).same rfl)
  obtain ⟨u, rep, kept, low, eq⟩ := Block.reaches (region := reader) (g := Console.statementSlice - 11)
    (start.at_reset ok sent) path
  refine ⟨pc, g, v, u, dest, enough, ⟨rep, kept.base, kept.stack, ?_, ?_⟩,
    (start.enter ok sent).trans eq⟩
  · rw [kept.memory _ _ (by decide) (by decide)]
    exact Entry.saved_slot _
  · constructor
    · intro i lo hi ne
      exact (low i ⟨hi, ne⟩).trans (submit_preserves s ok i lo hi)
    · intro p n lo hi apart
      have bound := ok.bound
      unfold capacity at bound
      rw [kept.memory _ _ lo hi, Entry.frame_apart _ p n hi apart,
        sent.preserved p n (by omega) hi]

theorem read_first {line : List UInt8} (ok : LineOK line) {t : MachineState}
    (sent : Transferred Console.workspace line t) :
    ∃ pc g s u, Destination {} line (Spec.parseInput line Spec.textKeywords) pc s ∧ available ≤ g ∧
      Result Ready.initial Console.workspace pc s u ∧
      Console.cycle .terminal Console.statementSlice (.running none t) =
        Console.cycle .terminal g (.running none u) :=
  read_prompt Ready.boot ok sent

end GWBasic.Proofs.Text.Reader
