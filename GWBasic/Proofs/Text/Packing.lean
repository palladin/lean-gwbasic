import GWBasic.Proofs.Text.Trim
import GWBasic.Proofs.Text.TokenLoop
import GWBasic.Proofs.Interactive.Lexical.Capacity

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry (located)
open Interactive.Entry.Reader (chars)
open Interactive.Entry.Scan (Tape allowance)
open Interactive.Entry.Scan.Extended (region warning exec)
open Spec.Tokenizer (scanLine listing listingCode)
open Kraken.AArch64 (MachineState)

def warnings (n : Nat) := (List.replicate n "Overflow\r\n".toUTF8.data.toList).flatten

theorem warnings_succ (n : Nat) : warnings (n + 1) = "Overflow\r\n".toUTF8.data.toList ++ warnings n := by
  rw [warnings, List.replicate_succ, List.flatten_cons]
  rfl

theorem repeat_warning (n : Nat) (x : Block.Trace) :
    Nat.repeat warning n x = output (warnings n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change warning (Nat.repeat warning n x) = _
    rw [ih, warnings_succ]
    rfl

def reserve := Interactive.Entry.Extended.Trim.budget - (4 + 3072 * capacity)

variable {packed : Spec.Workspace} {line : List UInt8} {sc : Scanner packed line}

def bytes (ready : Scanning sc) := stream ready.text.length false (chars ready.text)

def tokens (sc : Scanner packed line) := scanLine (chars sc.text) Spec.textKeywords

def submittedLine (sc : Scanner packed line) (n : Nat) : Spec.Line :=
  ⟨n,(tokens sc).1,listing (chars sc.text) Spec.textKeywords⟩

def classified (sc : Scanner packed line) : Spec.Input :=
  sc.number.elim (.direct (tokens sc).1) (fun n => .edit (submittedLine sc n))

theorem warnings_spec (sc : Scanner packed line) (w : Spec.Workspace) (env : Spec.Environment) :
    command w env line = output (warnings (tokens sc).2)
      (Spec.Session.submitInput .terminal env (Spec.submit {work := w} line) (classified sc)) := by
  rw [command, sc.input]
  change Spec.Session.submitInput .terminal env (Spec.submit {work := w} line)
    (Nat.repeat Spec.Input.overflow (tokens sc).2 (classified sc)) = _
  generalize (tokens sc).2 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Spec.Session.submitInput _ _ _ (.overflow (Nat.repeat _ n _)) = _
    rw [Spec.Session.submitInput, ih, warnings_succ]
    rfl

theorem token_source (ready : Scanning sc) :
    tokens sc = scanLine.loop Spec.textKeywords ready.text.length false (chars ready.text) := by
  dsimp only [tokens, scanLine]
  rw [← ready.source, show (chars ready.text).length = ready.text.length by simp [chars]]

theorem listing_source (ready : Scanning sc) :
    listing (chars sc.text) Spec.textKeywords =
      some (Spec.expand (listingCode Spec.textKeywords ready.text.length false (chars ready.text))) := by
  dsimp only [listing]
  rw [← ready.source, show (chars ready.text).length = ready.text.length by simp [chars]]
  rfl

theorem bytes_fit (ready : Scanning sc) : (bytes ready).length ≤ 1275 := by
  have wt := Interactive.Entry.Flow.Lexical.loop_size ready.text.length false (chars ready.text) Spec.textKeywords
  rw [show (chars ready.text).length = ready.text.length by simp [chars]] at wt
  exact Nat.le_trans (stream_size ..) (Nat.le_trans (Interactive.Entry.Flow.packedWeight _)
    (Nat.mul_le_mul_left 5 (Nat.le_trans wt ready.tape.legal.bound)))

/-- The verified scanner prefix ends at the scanned label, before
writing the NUL terminator and choosing edit or statement mode. -/
structure Packed (ready : Scanning sc) where
  index : Nat
  mode : Bool
  cpu : CPU.State
  gas : Nat
  tape : Tape (protectedTape packed ready.cpu) (sc.number.getD 65535)
    index [] (bytes ready) mode cpu
  enough : reserve ≤ gas

theorem Packed.low {ready : Scanning sc} (p : Packed ready) (i : Nat)
    (lo : 256 ≤ i) (hi : i < 61440) :
    p.cpu.read (.ofNat 64 i) = ready.cpu.read (.ofNat 64 i) :=
  protected_bytes.mp p.tape.protectedBytes i lo hi

theorem pack (ready : Scanning sc) {u : MachineState}
    (rep : Block.Represents (located textpc%L.scan ready.cpu) u) :
    ∃ (p : Packed ready) (b : MachineState),
      Block.Represents (located textpc%L.scanned p.cpu) b ∧ CPU.PreservesUpper u.data b.data ∧
      Console.cycle .terminal ready.gas (.running none u) =
      output (warnings (tokens sc).2) (Console.cycle .terminal p.gas (.running none b)) := by
  have length := ready.tape.legal.bound
  have enough : reserve + 4 + allowance ready.text ≤ ready.gas := by
    have minimum : 4 + 3072 * capacity ≤ Interactive.Entry.Extended.Trim.budget := by decide
    have := ready.enough
    unfold reserve allowance
    omega
  obtain ⟨j, g, s, mode, staged, floor, run⟩ :=
    Interactive.Entry.Scan.Extended.loop ready.text.length (Nat.le_refl _) ready.tape enough
  rw [List.nil_append] at staged
  rw [← token_source ready, repeat_warning] at run
  unfold exec at run
  rw [Block.exit (region := region) (pc := textpc%L.scanned) (by decide +kernel)] at run
  obtain ⟨b, state, kept, _, eq⟩ := Block.emits rep run
  exact ⟨⟨j, mode, s, g, staged, floor⟩, b, state, kept, eq⟩

end GWBasic.Proofs.Text
