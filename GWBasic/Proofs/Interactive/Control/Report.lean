import GWBasic.Proofs.Interactive.Control.Messages

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Diagnostic

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas : Nat}
  {d : Spec.Diagnostic} {r : Running} {dst : Int64} {slots : Nat}

theorem ErrorText.run (code : ErrorText d dst) (h : Active s loc m slots)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Active {s with column := 0} loc t slots ∧
      exec (gas+14+3*d.text.toUTF8.data.toList.length) (errorPC d) m =
        output (Display.margin s.column) (output d.text.toUTF8.data.toList (exec g dst t)) := by
  let len := d.text.toUTF8.data.toList.length
  obtain ⟨k, a, lo, start, fr, reset⟩ :=
    Display.startCall (errorPC d+4) (gas+2+3*len) h.width h.column
  obtain ⟨u, rfl⟩ : ∃ u, k = u+3*len+2 := ⟨k-(3*len+2), by omega⟩
  let b := a.put .X30 (errorPC d+8).toUInt64.toBitVec
  have active := (h.col fr (column := 0) (by decide) reset).link (errorPC d+8).toUInt64.toBitVec
  have before : exec (u+3*len+2) (errorPC d+4) a = exec (u+3*len) (errorPC d+8) b := by
    rw [code.notice, more (step%L.device_diagnostic _), CPU.returnPC, get_put, ite_eq_left rfl]
  obtain ⟨t, saved, out⟩ := code.text.frame b u
  refine ⟨u, t, by omega, active.keep saved, ?_⟩
  rw [show gas+14+3*d.text.toUTF8.data.toList.length = gas+2+3*len+11+1 by unfold len; omega,
    code.start, start, before, out]

theorem textLength (d : Spec.Diagnostic) : d.text.toUTF8.data.toList.length ≤ 21 := by
  cases d <;> decide +kernel

theorem report_spec (s : Spec.State) (loc : Option Nat) (d : Spec.Diagnostic)
    (plain : d ≠ .syntaxError ∨ loc = none) :
    Spec.report .terminal s loc d =
      Spec.startLine s.column (Spec.emit d.text (Spec.emit (whereAt loc) (ending s.work))) := by
  have noEdit : (do
      guard (d == Spec.Diagnostic.syntaxError)
      let n ← loc
      (← s.work.target n).head?) = none := by
    rcases plain with ne | rfl
    · cases d <;> first | contradiction | rfl
    · cases d <;> rfl
  unfold Spec.report
  simp only [noEdit, Option.elim_none, Spec.notice]
  have msg : (d.text ++ whereAt loc ++ "\r\n").toUTF8.data.toList =
      (d.text.toUTF8.data.toList ++ (whereAt loc).toUTF8.data.toList) ++ [13, 10] := by
    change encoded (d.text ++ whereAt loc ++ "\r\n") = _
    rw [encoded_append, encoded_append]
    rfl
  unfold Spec.emit ending whereAt at *
  simp only [msg, output_append, Spec.emit]
  rfl

theorem report (h : Active s loc m slots) (plain : d ≠ .syntaxError ∨ loc = none)
    (enough : 211 ≤ gas) :
    Match r (Spec.report .terminal s loc d) (exec gas (errorPC d) m) := by
  have := textLength d
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+14+3*d.text.toUTF8.data.toList.length :=
    ⟨gas-(14+3*d.text.toUTF8.data.toList.length), by omega⟩
  have lo : 134 ≤ k := by omega
  rw [report_spec _ _ _ plain]
  by_cases syntaxErr : d = .syntaxError
  · subst d
    obtain rfl := plain.resolve_left (by simp)
    obtain ⟨g, t, left, active, run⟩ := Messages.syntaxError.run h k
    obtain ⟨m, rfl⟩ := splitGas g 2
    rw [run, more (step%L.syntax_104 _), more (step%L.syntax_108 _), compared_eq, active.direct, ite_eq_left (by decide)]
    exact Match.start _ (Match.output _ (location (s := {s with column := 0}) (active.cmp .X24 1) (by omega)))
  obtain ⟨dst, code, next⟩ := label syntaxErr
  obtain ⟨g, t, left, active, run⟩ := code.run h k
  obtain ⟨u, rfl⟩ := splitGas g 1
  rw [run, next]
  exact Match.start _ (Match.output _ (location (s := {s with column := 0}) active (by omega)))

verify_pc L.Linterrupt

theorem interrupted (h : Active s loc m) (pending : s.pending = .interrupted loc) (pc : m.pc = pc%L.Linterrupt) :
    Matches (Related r) (Spec.Session.execute s) (Model.execute none m) := by
  rw [Spec.Session.execute, Spec.Session.executeWith, Spec.step, pending]
  have machine : Model.execute none m = exec slice pc%L.Linterrupt m := by
    unfold exec segment Model.execute Model.executeWith
    rw [show located pc%L.Linterrupt m = m by unfold located; rw [← pc]]
  rw [machine, show slice = (slice-1)+1 from rfl, more (step%L.Linterrupt _)]
  exact report (d := .stopped) h (.inl (by decide)) (by decide)

end GWBasic.Proofs.Interactive.Entry.Flow
