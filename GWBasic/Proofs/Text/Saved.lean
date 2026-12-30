import GWBasic.Proofs.Text.Variables

/-! A concrete invariant for the command prompt, independent of the
relation used at statement boundaries or during INPUT. -/

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)

structure Saved (w : Spec.Workspace) (env : Spec.Environment) (packed : Spec.Workspace)
    (s : CPU.State) (m : MachineState) : Prop where
  table : Table w packed
  cells : w.vars = packed.vars
  fits : Spec.textUsed w.lines + Variables.occupied env.bindings ≤ 60300
  persistent : Persistent env m.data
  variables : Variables env s m.data

variable {w env packed s m line}

namespace Saved

theorem boot : Saved {} {} {} Ready.initial Console.workspace :=
  ⟨.empty, rfl, by decide, .boot, .boot⟩

theorem unchanged {a b} (before : Saved w env packed s m) (kept : Preserved s m a b) :
    Saved w env packed a b := by
  refine ⟨before.table, before.cells, before.fits, before.persistent.keep kept.stable (by
      unfold Zero.Mapped
      rw [kept.high _ _ (by decide) (by decide) (by decide)]
      exact before.persistent.scratch),
    before.variables.keep (fun i lo hi => kept.low i (by omega) (by omega) (by omega))
      (kept.high _ _ (by decide) (by decide) (by decide))
      (kept.high _ _ (by decide) (by decide) (by decide))⟩

theorem selected (before : Saved w env packed s m) (c : AtCommand packed s m line) :
    Saved w env packed c.selected.cpu c.machine := by
  have scanned := before.unchanged c.start.memory
  refine ⟨before.table, before.cells, before.fits, scanned.persistent.keep (.upper c.kept) (by
      unfold Zero.Mapped
      rw [c.kept.memory _ _ (by decide) (by decide)]
      exact scanned.persistent.scratch),
    before.variables.keep (fun i lo hi => c.low i (by omega) hi (by omega)) ?_ ?_⟩
  all_goals rw [c.kept.memory _ _ (by decide) (by decide),
    c.start.memory.high _ _ (by decide) (by decide) (by decide)]

theorem cleared {w' packed' a b} (before : Saved w env packed s m)
    (stored : Stored packed' a) (table : Table w' packed') (cells : w'.vars = packed'.vars)
    (types : bytesAt a 912 Zero.defaults) (reset : Zero.Changed m.data b.data) :
    Saved w' env.clear packed' a b := by
  refine ⟨table,cells,?_,(before.persistent.keep reset.stable (by
      unfold Zero.Mapped
      rw [reset.memory _ _ (by decide) (by decide) (by decide) (by decide)]
      exact before.persistent.scratch)).clear,
    Variables.clear _ reset.empty types⟩
  rw [table.used]
  exact stored.capacity

end Saved

/-- All output is accounted for, with the next keyboard request left
to the session loop. -/
inductive Returned : Cycle Spec.Session.Context → Cycle State → Prop where
  | close : Returned (.pure (.done (.ok ()))) (.pure (.done (.ok ())))
  | prompt {w env packed a b} (msg : List UInt8)
      (ready : Ready packed a b) (saved : Saved w env packed a b) :
      Returned (output msg (.pure (.next (editing w env ⟨.editing, []⟩))))
        (output msg (.pure (.next (accept [] b))))

private theorem reported (d : Spec.Diagnostic) (w : Spec.Workspace) (env : Spec.Environment)
    (line : List UInt8) :
    Spec.Session.lift env
      (Spec.report .terminal {work := w, pending := .submit line} none d) =
      output (d.text ++ "\r\nOk\r\n").toUTF8.data.toList
        (.pure (.next (editing w env ⟨.editing, []⟩))) := by
  cases d <;> rfl

/-- Compare the independent edit operation, including the text-size
capacity check, to execution of the physical interpreter. -/
theorem numbered_correct (before : Saved w env packed s m) (c : AtCommand packed s m line)
    {n} (number : c.scanner.number = some n) : Returned (c.spec w env) c.run := by
  have edits := before.table.edit c number
  have run := numbered c before.table.valid.toListing number before.variables.slots
  have start := before.selected c
  rw [AtCommand.spec, classified, number]
  change Returned (Spec.Session.submitInput .terminal env (Spec.submit {work := w} line)
    (.edit (submittedLine c.scanner n))) c.run
  rw [Spec.Session.submitInput]
  simp only [Spec.submit]
  generalize w.editWith Spec.textUsed (submittedLine c.scanner n) = src at edits ⊢
  generalize packed.edit ⟨n,Record.body c,none⟩ = dst at edits run
  generalize c.run = execution at run ⊢
  cases edits with
  | ok table vars cells =>
    cases run with
    | committed ready types reset =>
      exact .prompt [] ready (start.cleared ready.stored table (vars.trans cells.symm) types reset)
  | error d =>
    cases run with
    | rejected ready kept =>
      simp only
      rw [reported]
      exact .prompt _ ready (start.unchanged kept)

end GWBasic.Proofs.Text
