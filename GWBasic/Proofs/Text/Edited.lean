import GWBasic.Proofs.Text.Edit
import GWBasic.Proofs.Text.EditErrors

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry (located)
open Interactive.Entry.Store.Extended (Listing Written)
open Kraken.AArch64 (MachineState)

variable {packed s m line}

theorem AtCommand.here (c : AtCommand packed s m line) :
    Reader.Result c.selected.cpu c.machine (destination c.scanner) c.selected.cpu c.machine := by
  refine ⟨c.rep, c.kept.base.trans c.start.base, c.kept.stack.trans c.start.stack, ?_,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
  rw [c.kept.memory _ _ (by decide) (by decide), c.start.slot]

theorem AtCommand.unchanged (c : AtCommand packed s m line) {pc t v}
    (rep : Block.Represents (located pc t) v)
    (upper : CPU.PreservesUpper c.machine.data v.data) (mem : t.mem = c.selected.cpu.mem) :
    Reader.Result c.selected.cpu c.machine pc t v := by
  refine c.here.advance rep upper ?_
  intro i _ _ _
  rw [CPU.State.read, mem]
  rfl

inductive Edited (c : AtCommand packed s m line) :
    Except Spec.Diagnostic Spec.Workspace → Cycle State → Prop where
  | written {ls n gas t v} (update : Written ls n t) (enough : 1900 ≤ gas)
      (rep : Block.Represents (located textpc%L.edited t) v)
      (kept : CPU.PreservesUpper c.machine.data v.data) :
      Edited c (.ok {lines := ls, current := n}) (Console.cycle .terminal gas (.running none v))
  | rejected {d a b} (back : Ready packed a b)
      (kept : Preserved c.selected.cpu c.machine a b) :
      Edited c (.error d)
        (output (d.text ++ "\r\nOk\r\n").toUTF8.data.toList (.pure (.next (accept [] b))))

/-- Both pre-commit failures print their complete diagnostic, including
the final prompt, and return to editing the unchanged workspace. -/
theorem edited (c : AtCommand packed s m line) {n}
    (listing : Listing packed.lines) (numbered : c.scanner.number = some n) :
    Edited c (packed.edit ⟨n,Record.body c,none⟩) c.run := by
  have reached := edit c listing numbered
  generalize result : packed.edit ⟨n,Record.body c,none⟩ = answer at reached ⊢
  generalize run : c.run = x at reached ⊢
  cases reached with
  | written update enough rep kept => exact .written update enough rep kept
  | full work mem enough rep kept =>
    obtain ⟨a, b, back, same, path⟩ :=
      Reader.memoryError_prompt work (c.unchanged rep kept mem) enough
    rw [path]
    exact .rejected back same
  | missing work mem enough rep kept =>
    obtain ⟨a, b, back, same, path⟩ :=
      Reader.undefinedLine_prompt work (c.unchanged rep kept mem) enough
    rw [path]
    exact .rejected back same

end GWBasic.Proofs.Text
