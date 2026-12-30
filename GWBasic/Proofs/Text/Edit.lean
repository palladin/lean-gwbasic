import GWBasic.Proofs.Text.Record
import GWBasic.Proofs.Interactive.Store.Edit

/-! Transfer the record-editing algorithm to the physical text-mode
machine. The only exits here are the variable reset and two diagnostic
routines. A rejected edit leaves every program and variable byte intact. -/

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry (located Context)
open Interactive.Entry.Store.Extended
open Kraken.AArch64 (MachineState)

namespace Record

private theorem unit_ok {first ts} (ok : Interactive.Entry.Store.CodeOK ts) :
    CodeOK (unit first ts) := by
  intro c hc
  unfold unit at hc
  split at hc
  · have := ok c hc
    exact ⟨this.1, Nat.le_trans this.2 (by decide)⟩
  · rename_i b eq
    simp only [List.mem_singleton, Spec.Token.char.injEq] at hc
    subst c
    split at eq
    · have large := (marker eq).1
      unfold Printable
      rw [Interactive.Entry.Reader.char_code]
      have := b.toNat_lt
      omega
    · contradiction

theorem pack_ok (fuel : Nat) (target : Bool) {cs : List Char}
    (h : Interactive.Entry.Store.Text cs) : CodeOK (pack fuel target cs) := by
  induction fuel generalizing target cs with
  | zero => intro c hc; contradiction
  | succ n ih =>
    cases cs with
    | nil => intro c hc; contradiction
    | cons c cs =>
      have ⟨ok, tail⟩ := Interactive.Entry.Store.chunk_ok h target
      rw [pack]
      exact CodeOK.append (unit_ok ok) (ih _ tail)

theorem body_ok {packed s m line} (c : AtCommand packed s m line) : CodeOK (body c) := by
  apply pack_ok
  intro d hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact c.source.tape.legal.printable b hb

end Record

inductive Edit (w : Spec.Workspace) (s : CPU.State) (m : MachineState) :
    Except Spec.Diagnostic Spec.Workspace → Cycle State → Prop where
  | written {ls n g t v} (update : Written ls n t) (enough : 1900 ≤ g)
      (rep : Block.Represents (located textpc%L.edited t) v)
      (kept : CPU.PreservesUpper m.data v.data) :
      Edit w s m (.ok {lines := ls, current := n}) (Console.cycle .terminal g (.running none v))
  | full {n g t v} (work : Context w n t) (mem : t.mem = s.mem) (enough : 82 ≤ g)
      (rep : Block.Represents (located textpc%L.memoryError t) v)
      (kept : CPU.PreservesUpper m.data v.data) :
      Edit w s m (.error .memory) (Console.cycle .terminal g (.running none v))
  | missing {n g t v} (work : Context w n t) (mem : t.mem = s.mem) (enough : 106 ≤ g)
      (rep : Block.Represents (located textpc%L.undefinedLine t) v)
      (kept : CPU.PreservesUpper m.data v.data) :
      Edit w s m (.error .undefinedLine) (Console.cycle .terminal g (.running none v))

private theorem transfer_edit {w s m result gas}
    (rep : Block.Represents (located textpc%L.edit s) m)
    (step : EditResult w s result (exec gas textpc%L.edit s)) :
    Edit w s m result (Console.cycle .terminal gas (.running none m)) := by
  generalize eq : exec gas textpc%L.edit s = run at step
  cases step with
  | written update enough =>
    unfold exec at eq
    rw [Block.exit (region := region) (pc := textpc%L.edited) (by decide +kernel)] at eq
    obtain ⟨v, valid, kept, _, path⟩ := Block.reaches rep eq
    rw [path]
    exact .written update enough valid kept
  | full work mem enough =>
    unfold exec at eq
    rw [Block.exit (region := region) (pc := textpc%L.memoryError) (by decide +kernel)] at eq
    obtain ⟨v, valid, kept, _, path⟩ := Block.reaches rep eq
    rw [path]
    exact .full work mem enough valid kept
  | missing work mem enough =>
    unfold exec at eq
    rw [Block.exit (region := region) (pc := textpc%L.undefinedLine) (by decide +kernel)] at eq
    obtain ⟨v, valid, kept, _, path⟩ := Block.reaches rep eq
    rw [path]
    exact .missing work mem enough valid kept

theorem edit {packed s m line n} (c : AtCommand packed s m line)
    (listing : Listing packed.lines) (numbered : c.scanner.number = some n) :
    Edit packed c.selected.cpu c.machine (packed.edit ⟨n,Record.body c,none⟩) c.run := by
  have rep := c.rep
  rw [destination, numbered] at rep
  apply transfer_edit rep
  apply edit_result listing (c.scanner.bound _ numbered) (Record.body_ok c) _
    (Nat.le_trans (by decide) c.selected.enough)
  have ready := c.selected.staged
  rw [numbered, ← Record.encoded c] at ready
  exact ready

end GWBasic.Proofs.Text
