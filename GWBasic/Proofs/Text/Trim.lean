import GWBasic.Proofs.Text.Command
import GWBasic.Proofs.Interactive.Tape

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry (located)
open Interactive.Entry.Scan (Tape Base)
open Kraken.AArch64 (MachineState)

/-- Preserve every byte between the editor page and the staging area,
including type defaults and named variable records. -/
def protectedTape (packed : Spec.Workspace) (s : CPU.State) :
    Interactive.Entry.Scan.Environment where
  work := packed
  direct := 0
  start := 256
  saved := (List.range (61440 - 256)).map fun i => s.read (.ofNat 64 (256 + i))
  low := by rw [List.length_map, List.length_range]; decide

theorem protected_bytes {packed s t} :
    bytesAt t (protectedTape packed s).start (protectedTape packed s).saved ↔
      ∀ i, 256 ≤ i → i < 61440 → t.read (.ofNat 64 i) = s.read (.ofNat 64 i) := by
  unfold bytesAt
  simp only [protectedTape, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  constructor
  · intro h i lo hi
    have read := h (i - 256) (by omega)
    rw [Nat.add_sub_of_le lo] at read
    exact read
  · intro h i hi
    exact h _ (by omega) (by omega)

/-- The text scanner starts exactly at the trimmed source with no
output bytes staged. X2 is its input index and X3 its staging cursor. -/
structure Scanning {packed line} (sc : Scanner packed line) where
  text : List UInt8
  index : Nat
  cpu : CPU.State
  gas : Nat
  source : Interactive.Entry.Reader.chars text =
    Spec.Tokenizer.trim (Interactive.Entry.Reader.chars sc.text)
  tape : Tape (protectedTape packed cpu) (sc.number.getD 65535) index text [] false cpu
  empty : bytesAt cpu 877 [0]
  enough : Interactive.Entry.Extended.Trim.budget ≤ gas

theorem trim {packed line s m u} (sc : Scanner packed line) (ok : LineOK line)
    (start : Reader.Result s m textpc%L.directInput sc.state u) :
    ∃ (ready : Scanning sc) (b : MachineState), Reader.Result s m textpc%L.scan ready.cpu b ∧
      Console.cycle .terminal sc.gas (.running none u) =
      Console.cycle .terminal ready.gas (.running none b) := by
  obtain ⟨xs, i, v, g, src, ok', work, bound, input, x2, x3, x12, enough, run⟩ :=
    Interactive.Entry.Extended.Trim.prepare sc ok
  have length := ok'.bound
  have tape : Tape (protectedTape packed v) (sc.number.getD 65535) i xs [] false v := by
    refine ⟨⟨work.stored, work.limit, work.direct, work.column, work.number,
      protected_bytes.mpr (fun _ _ _ => rfl), Interactive.Entry.Scan.notVal sc⟩, ok', bound, ?_, input, bytesAt.nil, x2, x3, x12⟩
    unfold capacity at length
    simp
    omega
  unfold Interactive.Entry.Extended.Trim.exec at run
  rw [Block.exit (region := Interactive.Entry.Extended.Trim.region)
    (pc := textpc%L.scan) (by decide +kernel)] at run
  obtain ⟨b, rep, kept, low, eq⟩ := Block.reaches start.rep run
  exact ⟨⟨xs, i, v, g, src, tape, work.empty, enough⟩, b,
    start.advance rep kept (fun j lo hi _ => low j ⟨lo, hi⟩), eq⟩

end GWBasic.Proofs.Text
