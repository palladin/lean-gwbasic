import GWBasic.Proofs.Text.Files.Model

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

open AArch64.ProgramFile (capture)

variable {P : Invariant} {w : Spec.Workspace} {env : Spec.Environment}
  {x : Cycle Spec.Session.Context} {y : Cycle State} {bs : List UInt8}

/-- A sequence of writes contributes exactly its bytes to the private
file buffer. The continuation is left intact. -/
theorem writes (h : Matches (Related P) (output bs x) y) (rev : List UInt8) :
    ∃ z, Matches (Related P) x z ∧ capture rev y = capture (bs.reverse ++ rev) z := by
  induction bs generalizing rev y with
  | nil => exact ⟨_,h,rfl⟩
  | cons b bs ih =>
    change Matches _ (.impure (.writeByte b) (fun _ => output bs x)) _ at h
    cases h with
    | request _ rest =>
      obtain ⟨z,tail,eq⟩ := ih (rest ()) (b :: rev)
      refine ⟨z,tail,?_⟩
      rw [capture, List.reverse_cons, List.append_assoc]
      exact eq

theorem captured (answers : Answers P)
    (h : Matches (Related P) (output bs (.pure (.next (editing w env ⟨.editing, []⟩)))) y)
    (rev : List UInt8) :
    ∃ e m, capture rev y = .ok (bs.reverse ++ rev, .input e m) ∧ Fits w env m := by
  obtain ⟨z,tail,eq⟩ := writes h rev
  cases tail with
  | next rep =>
    obtain ⟨e,m,rfl,good⟩ := prompt_inv answers rep
    exact ⟨e,m,eq,good⟩

end GWBasic.Proofs.Text.Files
