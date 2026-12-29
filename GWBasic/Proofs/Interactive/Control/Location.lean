import GWBasic.Proofs.Interactive.Control.Prompt

/-! A diagnostic reports its origin only in a running program. The
line number is the current statement's, independent of LIST's range. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Diagnostic

verify_pc L.location_40 .. L.location_44

theorem in_message : Message pc%L.location_8 pc%L.location_40 " in ".toUTF8.data.toList := by emit_bytes

variable {r : Running} {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas : Nat}

def ending (w : Spec.Workspace) : Spec.Response := Spec.emit "\r\n" (Spec.emit "Ok\r\n" (Spec.accept w))

def whereAt (origin : Option Nat) : String := origin.elim "" (fun n => " in " ++ toString n)

theorem endMessage {d} (h : Active s loc m d) (enough : 40 ≤ gas) :
    Match r (ending s.work) (exec gas pc%L.endMessage m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 40
  obtain ⟨a, nl, keep, zero⟩ := Display.newline (m.put .X30 pc%L.ok) (k+30)
  have active := (h.link pc%L.ok).col keep (column := 0) (by decide) zero
  rw [more (step%L.endMessage _), nl, CPU.returnPC, get_put, ite_eq_left rfl]
  exact Match.output _ (prompt active (by omega : 30 ≤ k+30))

private theorem number {d} (h : Active s (some n) m d) (enough : 118 ≤ gas) :
    Match r (Spec.emit (toString n) (ending s.work)) (exec gas pc%L.location_40 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 118
  have ⟨bound, val⟩ := h.location n rfl
  let a := m.put .X16 (m.get .X12)
  have fr : Frame m a [.X16] := Frame.refl.put (by decide)
  have value : a.get .X16 = .ofNat 64 n := by simp [a, get_put, val]
  obtain ⟨g, t, lo, out, saved⟩ := Display.unsignedCall pc%L.endMessage (k+40) (by omega) value
  have active := (h.keep fr).keep saved
  have go : exec (k+118) pc%L.location_40 m = output (encoded (toString n)) (exec g pc%L.endMessage t) :=
    (more (step%L.location_40 m)).trans ((more (step%L.location_44 a)).trans out)
  rw [go]
  exact Match.output _ (endMessage active (by omega))

theorem location {d} (h : Active s loc m d) (enough : 132 ≤ gas) :
    Match r (Spec.emit (whereAt loc) (ending s.work)) (exec gas pc%L.location m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 132
  rw [more (step%L.location _), more (step%L.location_4 _), compared_eq, h.direct]
  cases loc with
  | none =>
    rw [ite_eq_left (by decide)]
    exact endMessage (h.cmp _ _) (by omega)
  | some n =>
    rw [ite_eq_right (by change ¬((1 : Word) == 0) = true; decide)]
    obtain ⟨t, fr, out⟩ := in_message.frame (compared m .X24 0) (k+118)
    have active := (h.cmp .X24 0).keep fr
    have msg : Spec.emit (whereAt (some n)) (ending s.work) =
        output " in ".toUTF8.data.toList (Spec.emit (toString n) (ending s.work)) := by
      change output (encoded (" in " ++ toString n)) _ = _
      rw [encoded_append, output_append]; rfl
    change Match _ _ (exec (k+118+3*" in ".toUTF8.data.toList.length) pc%L.location_8 (compared m .X24 0))
    rw [msg, out]
    exact Match.output _ (number active (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow
