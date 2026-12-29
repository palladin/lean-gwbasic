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

/-- Returning to the prompt discards the continuation stack. NEW can
therefore use this rule after erasing all the lines it referred to. -/
theorem promptReady (valid : Store.Valid s.work) (work : Stored s.work m)
    (limit : m.get .X11 = .ofNat 64 (Store.start s.work.lines))
    (width : s.column ≤ 80) (column : m.get .X13 = .ofNat 64 s.column)
    (direct : m.get .X24 = mode loc) (enough : 30 ≤ gas) :
    Match r (Spec.prompt .terminal s) (exec gas pc%L.ok m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 30
  obtain ⟨g, a, lo, start, fr, _⟩ := Display.startCall pc%L.ok_4 (k+18) width column
  obtain ⟨u, rfl⟩ := splitGas g 18
  have prelude : exec (k+30) pc%L.ok m =
      output (Display.margin s.column) (exec (u+16) pc%L.ok_8 (a.put .X30 pc%L.ok_8)) := by
    rw [more (step%L.ok _)]
    refine start.trans ?_
    rw [more (step%L.ok_4 _), more (step%L.device_prompt _), CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨t, keep, emit⟩ := ok_message.frame (a.put .X30 pc%L.ok_8) (u+4)

  rw [prelude, Spec.prompt]
  apply Match.start
  rw [show (u+16) = (u+4+3*([79, 107, 13, 10] : List UInt8).length) from rfl, emit]
  apply Match.output
  have saved (x : XReg) (hx : x ∈ [XReg.X9,.X11,.X24]) : t.get x = m.get x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      rw [keep.reg _ (by decide),get_put,ite_eq_right (by decide),fr.reg _ (by decide)]
  have ok : Stored s.work t := transfer work (keep.mem.trans fr.mem) (saved _ (by decide))
    (by rw [saved _ (by decide),← program_size]; exact limit)
  have ne : (compared t .X24 2).equal = false := by
    rw [compared_eq, saved _ (by decide), direct]
    cases loc <;> rfl
  rw [more (step%L.ok_40 _), more (step%L.ok_44 _), ne, ite_eq_left (by decide)]
  obtain ⟨z, stored, back⟩ := acceptStored (s := compared t .X24 2)
    (transfer ok rfl rfl (by rw [get_compared,saved _ (by decide),← program_size]; exact limit))
    (by rw [get_compared,saved _ (by decide),← program_size]; exact limit) u
  rw [back]
  exact Match.accept valid stored

theorem prompt {d} (h : Active s loc m d) (enough : 30 ≤ gas) :
    Match r (Spec.prompt .terminal s) (exec gas pc%L.ok m) :=
  promptReady h.valid h.stored h.limit h.width h.column h.direct enough

end GWBasic.Proofs.Interactive.Entry.Flow
