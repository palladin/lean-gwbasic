import GWBasic.Proofs.Interactive.Commands

/-! A numbered edit either updates the represented workspace or reports
an error and preserves the previous workspace. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Store (Valid)
open Scan (Ready remaining)

def process (w : Spec.Workspace) (line : List UInt8) (input : Spec.Input) :=
  mapNext Spec.Session.resumeBasic
    (Spec.processInput .terminal {work := w, pending := .submit line} input)

namespace Store

variable {running : Running} {w : Spec.Workspace} {l : Spec.Line} {line : List UInt8}
  {gas : Nat} {s : CPU.State}

private theorem reported (d : Spec.Diagnostic) (w : Spec.Workspace) (line : List UInt8) :
    mapNext Spec.Session.resumeBasic
      (Spec.report .terminal {work := w, pending := .submit line} none d) =
      output (d.text ++ "\r\nOk\r\n").toUTF8.data.toList
        (.pure (.next (.input ⟨.editing, []⟩ w))) := by
  cases d <;> rfl

theorem edit_matches (valid : Valid w) (small : l.number ≤ 65529) (src : Source l.body)
    (enough : remaining ≤ gas) (h : Ready w l.number (body l) s) (plain : l.listing = none) :
    Matches (Related running) (process w line (.edit l)) (exec gas pc%L.edit s) := by
  have result := edit valid.toListing small src h enough
  unfold process
  rw [Spec.processInput]
  generalize eq : w.edit l = res at result ⊢
  generalize exec gas pc%L.edit s = run at result ⊢
  cases result with
  | ok stored =>
    have saved := valid.edit small src h.size eq plain
    exact .next (.input ⟨saved.1, stored⟩ LineOK.empty)
  | error stored =>
    dsimp only
    rw [reported]
    exact output_match _ (.next (.input ⟨valid, stored⟩ LineOK.empty))

end Store

end GWBasic.Proofs.Interactive.Entry
