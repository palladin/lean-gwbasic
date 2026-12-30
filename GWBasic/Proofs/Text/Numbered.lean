import GWBasic.Proofs.Text.Edited
import GWBasic.Proofs.Text.Scalars

/-! Every numbered line returns to the editor. Only success discards
variables. This lemma describes the result on the packed program. -/

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (Listing)
open Kraken.AArch64 (MachineState)

variable {packed s m line}

inductive Numbered (c : AtCommand packed s m line) :
    Except Spec.Diagnostic Spec.Workspace → Cycle State → Prop where
  | committed {w a b} (back : Ready w a b) (types : bytesAt a 912 Zero.defaults)
      (reset : Zero.Changed c.machine.data b.data) :
      Numbered c (.ok w) (.pure (.next (accept [] b)))
  | rejected {d a b} (back : Ready packed a b)
      (kept : Preserved c.selected.cpu c.machine a b) :
      Numbered c (.error d)
        (output (d.text ++ "\r\nOk\r\n").toUTF8.data.toList (.pure (.next (accept [] b))))

theorem numbered (c : AtCommand packed s m line) {n}
    (listing : Listing packed.lines) (number : c.scanner.number = some n)
    (slots : Zero.Slots m.data) :
    Numbered c (packed.edit ⟨n,Record.body c,none⟩) c.run := by
  have reached := edited c listing number
  generalize result : packed.edit ⟨n,Record.body c,none⟩ = answer at reached ⊢
  generalize run : c.run = x at reached ⊢
  cases reached with
  | rejected back kept => exact .rejected back kept
  | @written ls num gas v t written enough rep kept =>
    obtain ⟨g, rfl⟩ := Interactive.Entry.splitGas gas 1830
    have mapped := ((slots.preserved c.start.memory).keep c.kept).keep kept
    obtain ⟨a, b, reached, stored, limit, types, reset, path⟩ :=
      Zero.clear written rep (kept.base.trans c.here.base) mapped g
    have changed := reset.before kept
    have here : Reader.Result a b textpc%L.accept a b :=
      ⟨reached, changed.base.trans c.here.base, changed.stack.trans c.here.stack,
        (changed.memory _ _ (by decide) (by decide) (by decide) (by decide)).trans c.here.slot,
        ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
    obtain ⟨a', b', back, _, mem, upper, returned⟩ :=
      Reader.finishStored stored limit here (gas := g) (by omega)
    rw [path, returned]
    exact .committed back (types.same mem) (changed.after upper)

end GWBasic.Proofs.Text
