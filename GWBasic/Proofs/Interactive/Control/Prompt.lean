import GWBasic.Proofs.Interactive.Control.State

/-! Return from direct or stored execution. An open PRINT line is
finished before the next prompt. X24 = 2 (syntax correction) follows
a separate path into EDIT. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Diagnostic

variable {r : Running} {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas : Nat}

theorem accept (m : CPU.State) (gas : Nat) (cap : Capture) :
    segment (gas+2) pc%L.accept m cap =
      .pure (.next (Model.accept (cap.getD #[]).toList (located pc%L.accept_4 (m.put .X30 pc%L.accept_4)))) := by
  rw [internal (step%L.accept _)]
  have step := step%L.device_accept (m.put .X30 pc%L.accept_4)
  unfold atInstruction at step
  rw [segment, advance]
  unfold located at *
  rw [step, CPU.returnPC, get_put, ite_eq_left rfl]
  rfl

theorem accept_match (h : Active s loc m) (gas : Nat) :
    Match r (Spec.accept s.work) (exec (gas+2) pc%L.accept m) := by
  rw [← segment_none, accept]
  exact Match.accept h.valid ((h.link _).located _).stored

private theorem afterOK (h : Active s loc m) (gas : Nat) :
    Match r (Spec.accept s.work) (exec (gas+4) pc%L.ok_40 m) := by
  have ne : (compared m .X24 2).equal = false := by
    rw [compared_eq, h.direct]
    cases loc <;> rfl
  rw [more (step%L.ok_40 _), more (step%L.ok_44 _), ne, ite_eq_left (by decide)]
  exact accept_match (h.cmp _ _) gas

theorem prompt (h : Active s loc m) (enough : 30 ≤ gas) :
    Match r (Spec.prompt .terminal s) (exec gas pc%L.ok m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 30
  obtain ⟨g, a, lo, start, fr, reset⟩ := Display.startCall pc%L.ok_4 (k+18) h.width h.column
  obtain ⟨u, rfl⟩ := splitGas g 18
  have active := h.col fr (column := 0) (by decide) reset
  have prelude : exec (k+30) pc%L.ok m =
      output (Display.margin s.column) (exec (u+16) pc%L.ok_8 (a.put .X30 pc%L.ok_8)) := by
    rw [more (step%L.ok _)]
    refine start.trans ?_
    rw [more (step%L.ok_4 _), more (step%L.device_prompt _), CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨t, keep, emit⟩ := ok_message.frame (a.put .X30 pc%L.ok_8) (u+4)
  have last := (active.link pc%L.ok_8).keep keep
  rw [prelude, Spec.prompt]
  apply Match.start
  rw [show (u+16) = (u+4+3*([79, 107, 13, 10] : List UInt8).length) from rfl, emit]
  exact Match.output _ (afterOK last u)

end GWBasic.Proofs.Interactive.Entry.Flow
