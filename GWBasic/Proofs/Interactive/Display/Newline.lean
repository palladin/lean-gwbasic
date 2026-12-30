import GWBasic.Proofs.Interactive.Display.Unsigned

namespace GWBasic.Proofs.Interactive.Entry.Display

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

abbrev newlineRegs : List XReg := [.X0, .X13, .X28, .X30]

def margin (col : Nat) : List UInt8 := if col = 0 then [] else [13, 10]

theorem start_spec (col : Nat) (next : Cycle α) :
    Spec.startLine col next = output (margin col) next := by
  by_cases z : col = 0
  · subst col; rfl
  · rw [Spec.startLine, margin, ite_eq_right z, ite_eq_right (by simpa using z)]; rfl

private theorem ordinary {gas g n pc dst s t}
    (h : segment gas pc s = Trace.emit (encoded (toString (n : Nat))) (segment g dst t)) :
    exec gas pc s = output (encoded (toString n)) (exec g dst t) := by
  have run := congrFun h none
  rw [Trace.normal] at run
  exact run

namespace Extended

export GWBasic.Proofs.Interactive.Entry.Extended.Diagnostic (more exec crlf)

private theorem ordinary {gas g n pc dst s t}
    (h : segment gas pc s = Trace.emit (encoded (toString (n : Nat))) (segment g dst t)) :
    exec gas pc s = output (encoded (toString n)) (exec g dst t) := h

end Extended

open GWBasic.Proofs.Interactive.Entry.Extended

both_images

theorem newline (s : CPU.State) (gas : Nat) :
    ∃ t, exec (gas+9) pc%L.newline s = output [13, 10] (exec gas (CPU.returnPC s .X30) t) ∧
      Frame s t newlineRegs ∧ t.get .X13 = 0 := by
  let a := s.put .X28 (s.get .X30)
  have init : Frame s a newlineRegs := Frame.refl.put (by decide)
  obtain ⟨b, fr, out⟩ := crlf.frame a (gas+2)
  have back : CPU.returnPC (b.put .X13 0) .X28 = CPU.returnPC s .X30 := by
    rw [CPU.returnPC, get_put, ite_eq_right (by decide), fr.reg _ (by decide)]
    simp [a, CPU.returnPC, get_put]
  refine ⟨b.put .X13 0, ?_, (init.trans (fr.weaken (by decide))).put (by decide), by simp [get_put]⟩
  refine (more (step%Diagnostic.L.newline _)).trans (out.trans ?_)
  rw [more (step%Diagnostic.L.newline_20 _), more (step%Diagnostic.L.newline_24 _), back]

theorem startLine {s : CPU.State} {col : Nat} (gas : Nat) (bound : col ≤ 80)
    (column : s.get .X13 = .ofNat 64 col) :
    ∃ g t, gas ≤ g ∧ exec (gas+11) pc%L.startLine s = output (margin col) (exec g (CPU.returnPC s .X30) t) ∧
      Frame s t newlineRegs ∧ t.get .X13 = 0 := by
  have zero : (compared s .X13 0#64).equal = true ↔ col = 0 := by
    rw [compared_eq, beq_iff_eq, column]
    exact Store.ofNat_eq (by omega) (by decide : 0 < 2^64)
  rw [more (step%Diagnostic.L.startLine _), more (step%Diagnostic.L.startLine_4 _), margin]
  by_cases h : col = 0
  · subst col
    rw [ite_eq_right (by simp [zero.mpr rfl]), more (step%Diagnostic.L.startLine_8 _), ite_eq_left rfl]
    exact ⟨gas+8, _, by omega, rfl, Frame.refl.cmp, column⟩
  · rw [ite_eq_left (by simp [← Bool.not_eq_true, zero, h]), ite_eq_right h]
    obtain ⟨t, out, keep, reset⟩ := newline (compared s .X13 0) gas
    exact ⟨_, _, Nat.le_refl _, out, Frame.refl.cmp.trans keep, reset⟩

theorem startCall {s : CPU.State} {col : Nat} (pc : Int64) (gas : Nat) (bound : col ≤ 80)
    (column : s.get .X13 = .ofNat 64 col) :
    ∃ g t, gas ≤ g ∧ exec (gas+11) pc%L.startLine (s.put .X30 pc.toUInt64.toBitVec) =
      output (margin col) (exec g pc t) ∧ Frame s t newlineRegs ∧ t.get .X13 = 0 := by
  let a := s.put .X30 pc.toUInt64.toBitVec
  have init : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, lo, run, fr, zero⟩ := startLine gas bound ((init.reg _ (by decide)).trans column)
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at run
  exact ⟨g, t, lo, run, (init.weaken (by decide)).trans fr, zero⟩

theorem unsignedCall {s : CPU.State} {n : Nat} (pc : Int64) (gas : Nat) (small : n ≤ 65535)
    (value : s.get .X16 = .ofNat 64 n) :
    ∃ g t, gas ≤ g ∧ exec (gas+76) pc%L.unsigned (s.put .X30 pc.toUInt64.toBitVec) =
      output (encoded (toString n)) (exec g pc t) ∧ Frame s t unsignedRegs := by
  let a := s.put .X30 pc.toUInt64.toBitVec
  have init : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, lo, out, fr⟩ := unsigned (gas+76) gas (Nat.le_refl _) small
    ((init.reg _ (by decide)).trans value)
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at out
  have run := ordinary out
  exact ⟨g, t, lo, run, (init.weaken (by decide)).trans fr⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Display
