import GWBasic.Proofs.Text.Packing

/-! Terminate the packed token stream and dispatch on X7. The result
keeps the original BASIC line, the exact packed bytes in memory, and
the state of the loaded text quotation at edit or statement. -/

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry (located leading leading_le)
open Interactive.Entry.Scan (Tape)
open Kraken.AArch64 (MachineState)

variable {packed : Spec.Workspace} {line : List UInt8}
  {sc : Scanner packed line} {next : Scanning sc}

private theorem command_tape (p : Packed next) :
    Tape (Interactive.Entry.Scan.command packed) (sc.number.getD 65535)
      p.index [] (bytes next) p.mode p.cpu := by
  have empty : bytesAt p.cpu 877 [0] := by
    refine bytesAt.cons.mpr ⟨?_, bytesAt.nil⟩
    rw [p.low 877 (by decide) (by decide)]
    exact (bytesAt.cons.mp next.empty).1
  have h := p.tape
  exact ⟨⟨h.stored, h.limit, h.direct, h.column, h.number, empty, h.notVal⟩,
    h.legal, h.bound, h.space, h.input, h.staged, h.source, h.dest, h.flag⟩

def destination (sc : Scanner packed line) : Int64 :=
  match sc.number with
  | none => textpc%L.statement
  | some _ => textpc%L.edit

private theorem target (sc : Scanner packed line) :
    sc.number.getD 65535 ≤ 65535 ∧
    Interactive.Entry.Scan.Select.entry (sc.number.getD 65535) = destination sc := by
  unfold destination Interactive.Entry.Scan.Select.entry
  cases h : sc.number with
  | none => exact ⟨Nat.le_refl _, rfl⟩
  | some n =>
    have bound := sc.bound n h
    change n ≤ 65535 ∧ (if n = 65535 then _ else _) = _
    rw [ite_eq_right (by omega)]
    exact ⟨by omega, rfl⟩

def remaining := reserve - (15 + 6 * (9 * capacity))

structure Selected (next : Scanning sc) where
  cpu : CPU.State
  gas : Nat
  staged : Interactive.Entry.Scan.Ready packed (sc.number.getD 65535) (bytes next) cpu
  low : ∀ i, 256 ≤ i → i < 61440 →
    cpu.read (.ofNat 64 i) = next.cpu.read (.ofNat 64 i)
  enough : remaining ≤ gas

theorem select (p : Packed next) {b : MachineState}
    (rep : Block.Represents (located textpc%L.scanned p.cpu) b) :
    ∃ (q : Selected next) (v : MachineState),
      Block.Represents (located (destination sc) q.cpu) v ∧ CPU.PreservesUpper b.data v.data ∧
      Console.cycle .terminal p.gas (.running none b) =
      Console.cycle .terminal q.gas (.running none v) := by
  have bound := bytes_fit next
  have available := p.enough
  have cost : remaining + 15 + leading (bytes next) * 6 ≤ p.gas := by
    have overhead : remaining + 15 + 1275 * 6 ≤ reserve := by decide
    have length := leading_le (bytes next)
    omega
  obtain ⟨enough, dest⟩ := target sc
  obtain ⟨g, t, left, staged, mem, path⟩ :=
    Interactive.Entry.Scan.Select.finish (command_tape p) bound enough (gas := p.gas) (by omega)
  have cut : Interactive.Entry.Scan.Select.region.cut (destination sc) = true := by
    unfold destination
    cases sc.number <;> rfl
  unfold Interactive.Entry.Scan.Select.exec at path
  rw [dest, Block.exit cut] at path
  obtain ⟨v, represented, kept, _, eq⟩ := Block.reaches rep path
  refine ⟨⟨t, g, staged, ?_, by omega⟩, v, represented, kept, eq⟩
  intro i lo hi
  rw [← p.low i lo hi]
  have same := write_other p.cpu (a := 61440 + (bytes next).length)
    (b := i) (by omega) (by omega) (by omega) 0
  rw [CPU.State.read, mem]
  exact same

end GWBasic.Proofs.Text
