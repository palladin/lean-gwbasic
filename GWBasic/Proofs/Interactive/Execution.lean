import GWBasic.Proofs.Interactive.Tokenizer
import GWBasic.Proofs.Interactive.Control.Resume

/-! A submitted line can return immediately, run a direct statement or
edit the stored listing. Overflow messages precede either scanner exit. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Flow (Dispatch Paused)
open Scan (Ready remaining)
open Reader (chars)

variable {w : Spec.Workspace} {line : List UInt8}

private theorem warn {input : Spec.Input} {run : Cycle Model.State}
    (h : Matches (Related Paused) (process w line input) run) (count : Nat) :
    Matches (Related Paused)
      (process w line (Nat.repeat Spec.Input.overflow count input)) (Nat.repeat Scan.warning count run) := by
  induction count with
  | zero => exact h
  | succ k ih =>
    change Matches _ (process w line (.overflow (Nat.repeat Spec.Input.overflow k input)))
      (Scan.warning (Nat.repeat Scan.warning k run))
    unfold process Scan.warning
    rw [Spec.processInput, Spec.emit, map_output]
    exact output_match _ ih

private def action (number : Option Nat) (body : Spec.Code) :=
  number.elim (Spec.Input.direct body) (fun n => .edit ⟨n, body, none⟩)

private theorem staged (dispatch : Dispatch) {number : Option Nat}
    (valid : Store.Valid w) (bound : ∀ n, number = some n → n ≤ 65529)
    {body gas s} (source : Source body) (enough : remaining ≤ gas)
    (ready : Ready w (number.getD 65535) (body.flatMap tokenBytes) s) :
    Matches (Related Paused) (process w line (action number body))
      (exec gas (Scan.entry (number.getD 65535)) s) := by
  cases number with
  | none => exact Flow.direct dispatch valid source enough ready
  | some n =>
    have small := bound n rfl
    have entry : Scan.entry n = pc%L.edit := ite_eq_right (by omega)
    rw [Option.getD_some, entry]
    exact Store.edit_matches (l := ⟨n, body, none⟩) valid small source enough ready rfl

private theorem submitted (sc : Scanner w line) :
    Spec.Session.execute (Spec.submit {work := w} line) =
      process w line (Spec.Tokenizer.input (action sc.number) (chars sc.text)) := by
  simp only [Spec.Session.execute, Spec.Session.executeWith, Spec.submit, Spec.step, sc.input]
  rfl

private theorem scanned (dispatch : Dispatch) (valid : Store.Valid w) (ok : LineOK line)
    (sc : Scanner w line) :
    Matches (Related Paused) (Spec.Session.execute (Spec.submit { work := w } line)) sc.run := by
  obtain ⟨g, t, enough, ready, run⟩ := Scan.tokenize sc ok
  have source : Source (Spec.Tokenizer.scanLine (chars sc.text)).1 := by
    refine ⟨sc.text, ⟨Nat.le_trans sc.suffix.length_le ok.bound, ?_⟩, rfl⟩
    exact fun b hb => ok.printable b (sc.suffix.subset hb)
  rw [submitted sc, run]
  exact warn (staged dispatch valid sc.bound source enough ready) _

theorem submit_matches (dispatch : Dispatch) {m} (work : Store.Valid w ∧ Stored w m)
    (ok : LineOK line) :
    Matches (Related Paused) (Spec.Session.execute (Spec.submit { work := w } line))
      (Model.execute none (CPU.submit m line)) := by
  rcases submit work.2 ok with ⟨msg, t, stored, source, target⟩ | ⟨sc, run⟩
  · rw [source, target]
    exact output_match msg (.next (.input ⟨work.1, stored⟩ LineOK.empty))
  · rw [run]
    exact scanned dispatch work.1 ok sc

end GWBasic.Proofs.Interactive.Entry
