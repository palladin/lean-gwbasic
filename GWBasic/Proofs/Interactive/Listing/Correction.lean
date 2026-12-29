import GWBasic.Proofs.Interactive.Listing.EditCommand

/-! A syntax error in a stored line announces the failing line and
enters EDIT for that line. Mode 2 survives the shared Ok printer. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

open Diagnostic

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {pre post : List Line} {l : Line}

verify_pc L.syntax_112 .. L.syntax_116
verify_pc L.ok_48 .. L.ok_56

namespace Correct

abbrev regs : List XReg := .X24 :: Display.unsignedRegs

theorem location (h : Active s (some n) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+96) pc%L.syntax_104 m =
      output (encoded (" in " ++ toString n)) (exec g pc%L.endMessage t) ∧
      Frame m t regs ∧ t.get .X24 = 2 := by
  obtain ⟨le, val⟩ := h.location n rfl
  let a := ((compared m .X24 1).put .X24 2)
  let b := compared a .X24 0
  have init : Frame m b regs := by unfold b a; keep_registers
  have mode : a.get .X24 = 2 := by simp [a, get_put]
  have prelude : exec (gas+96) pc%L.syntax_104 m = exec (gas+90) pc%L.location_8 b := by
    rw [more (step%L.syntax_104 _), more (step%L.syntax_108 _), compared_eq, h.direct,
      ite_eq_right (by change ¬ (!(1#64 == 1)) = true; decide),
      more (step%L.syntax_112 _), more (step%L.syntax_116 _), more (step%L.location _), more (step%L.location_4 _), compared_eq, mode,
      ite_eq_right (by decide)]
  obtain ⟨c, fr, out⟩ := in_message.frame b (gas+78)
  let d := c.put .X16 (c.get .X12)
  have keep : Frame m d regs := (init.trans (fr.weaken (by decide))).put (by decide)
  have value : d.get .X16 = .ofNat 64 n := by
    simp [d, get_put, fr.reg _ (by decide : XReg.X12 ∉ [XReg.X0, .X30]), init.reg _ (by decide : XReg.X12 ∉ regs), val]
  obtain ⟨g, t, left, run, saved⟩ := Display.unsignedCall pc%L.endMessage gas (by omega) value
  have number : exec (gas+78) pc%L.location_40 c = output (encoded (toString n)) (exec g pc%L.endMessage t) :=
    (more (step%L.location_40 c)).trans ((more (step%L.location_44 d)).trans run)
  refine ⟨g, t, left, ?_, keep.trans (saved.weaken (by decide)), ?_⟩
  · rw [prelude, encoded_append, output_append]
    change exec (gas+78+3*" in ".toUTF8.data.toList.length) pc%L.location_8 b = _
    rw [out, number]; rfl
  · rw [saved.reg _ (by decide)]
    unfold d
    rw [get_put, ite_eq_right (by decide), fr.reg _ (by decide)]
    exact mode

abbrev changed : List XReg := [.X0, .X7, .X13, .X24, .X28, .X30]

theorem prompt (flag : m.get .X24 = 2) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+41) pc%L.endMessage m =
      output [13, 10] (output [79, 107, 13, 10] (exec g pc%L.editLine t)) ∧
      Frame m t changed ∧ t.get .X24 = 0 ∧ t.get .X13 = 0 ∧ t.get .X7 = m.get .X12 := by
  let a := m.put .X30 pc%L.ok
  obtain ⟨b, nl, fr, zero⟩ := Display.newline a (gas+31)
  have ret : CPU.returnPC a .X30 = pc%L.ok := by unfold a CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl
  have first : exec (gas+41) pc%L.endMessage m = output [13,10] (exec (gas+31) pc%L.ok b) :=
    (more (step%L.endMessage _)).trans (by rw [ret] at nl; exact nl)
  obtain ⟨u, c, lo, start, keep, reset⟩ := Display.startCall (col := 0) pc%L.ok_4 (gas+19) (by decide) zero
  obtain ⟨k, rfl⟩ := splitGas u 19
  let d := c.put .X30 pc%L.ok_8
  have second : exec (gas+31) pc%L.ok b = exec (k+17) pc%L.ok_8 d := by
    rw [more (step%L.ok _)]
    refine start.trans ?_
    change exec (k+19) pc%L.ok_4 c = _
    rw [more (step%L.ok_4 _), more (step%L.device_prompt _), CPU.returnPC, get_put, ite_eq_left rfl]; rfl
  obtain ⟨e, msg, out⟩ := ok_message.frame d (k+5)
  have pre : Frame m e Display.newlineRegs :=
    (((show Frame m a Display.newlineRegs from Frame.refl.put (by decide)).trans fr).trans
      keep).trans ((Frame.refl.put (by decide : XReg.X30 ∈ Display.newlineRegs)).trans
        (msg.weaken (by decide)))
  have two := (pre.reg .X24 (by decide)).trans flag
  have col : e.get .X13 = 0 := by
    rw [msg.reg _ (by decide)]
    simp [d, get_put, reset]
  let f := (compared e .X24 2).put .X24 0
  let t := f.put .X7 (f.get .X12)
  have finish : exec (k+5) pc%L.ok_40 e = exec k pc%L.editLine t := by
    rw [more (step%L.ok_40 _), more (step%L.ok_44 _), compared_eq, two, ite_eq_right (by decide),
      more (step%L.ok_48 _), more (step%L.ok_52 _), more (step%L.ok_56 _)]
  refine ⟨k, t, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [first, second]
    have text : exec (k+17) pc%L.ok_8 d = _ := out
    rw [text, finish]
  · exact ((pre.weaken (by decide)).cmp.put (by decide)).put (by decide)
  all_goals simp [t, f, get_put, get_compared, col, pre.reg .X12 (by decide)]

end Correct

private theorem report_eq (s : Spec.State) (target : s.work.target l.number = some (l :: post)) :
    Spec.report .terminal s (some l.number) .syntaxError =
      Spec.startLine s.column (Spec.emit Spec.Diagnostic.syntaxError.text
        (Spec.emit (" in " ++ toString l.number)
          (Spec.emit "\r\n" (Spec.emit "Ok\r\n" (Spec.prefill s.work l))))) := by
  have found : (do
      guard (Spec.Diagnostic.syntaxError == Spec.Diagnostic.syntaxError)
      let n ← some l.number
      (← s.work.target n).head?) = some l := by
    change (s.work.target l.number).bind List.head? = _
    rw [target]; rfl
  unfold Spec.report
  simp only [found, Option.elim_some, Spec.notice, Spec.emit]
  change Spec.startLine _ (output (encoded ((_ ++ _) ++ _)) _) = _
  rw [encoded_append, encoded_append, output_append, output_append]
  rfl

theorem storedSyntax (render : Render) (h : Active s (some l.number) m)
    (split : s.work.lines = pre ++ l :: post) (enough : 1160000 ≤ gas) :
    Sim (Spec.report .terminal s (some l.number) .syntaxError) (exec gas pc%L.syntax m) := by
  have target := self_target h.valid.order split
  obtain ⟨le, _⟩ := h.location l.number rfl
  obtain ⟨k, rfl⟩ := splitGas gas 50
  obtain ⟨g, a, lo, active, err⟩ := Messages.syntaxError.run h k
  have first : exec (k+50) pc%L.syntax m = _ := err
  obtain ⟨u, rfl⟩ := splitGas g 96
  obtain ⟨v, b, left, whereMsg, saved, mode⟩ := Correct.location active u
  obtain ⟨j, rfl⟩ := splitGas v 41
  obtain ⟨g, t, spare, ok, fr, direct, zero, num⟩ := Correct.prompt mode j
  have limit := (fr.reg .X11 (by decide)).trans ((saved.reg _ (by decide)).trans active.limit)
  have mem := transfer active.stored (fr.mem.trans saved.mem)
    ((fr.reg .X9 (by decide)).trans (saved.reg _ (by decide))) (by rw [← program_size]; exact limit)
  have act : Active {s with column := 0} none t :=
    ⟨h.valid, mem, limit, Nat.zero_le _, zero, direct, active.frames.same (fr.mem.trans saved.mem), by simp⟩
  have value := num.trans ((saved.reg _ (by decide)).trans (active.location _ rfl).2)
  have edit := editLine (ref := .number l.number) render act le value (by omega : 1153339 ≤ g)
  have prefill : Spec.editLine .terminal {s with column := 0} none (.number l.number) =
      Spec.prefill s.work l := by
    rw [editResult_eq]
    change (match (s.work.target l.number).bind List.head? with
      | none => Spec.report .terminal {s with column := 0, work.current := l.number} none .undefinedLine
      | some x => Spec.prefill {s.work with current := l.number} x) = _
    rw [target]; rfl
  rw [prefill] at edit
  rw [first, whereMsg, ok, report_eq _ target]
  exact Match.start _ (Match.output _ (Match.output _ (Match.output _ (Match.output _ edit))))

theorem correction (render : Render) : Correction := by
  intro s p stop gas m status enough
  obtain ⟨loc, body, following⟩ := p
  obtain ⟨h, place, _⟩ := status
  dsimp only at h place ⊢
  cases place with
  | direct _ => exact report (d := .syntaxError) h (.inr rfl) (by omega)
  | stored split _ _ => exact storedSyntax render h split enough

end GWBasic.Proofs.Interactive.Entry.Flow
