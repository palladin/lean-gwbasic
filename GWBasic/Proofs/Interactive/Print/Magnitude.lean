import GWBasic.Proofs.Interactive.Print.Width

/-! The integer-row notice is silent on the terminal port. Both
branches write one sign cell, the magnitude and a trailing space. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Value)

variable {m : CPU.State} {str : String} {v : Value}

verify_pc L.checkIntegerRow .. L.numberSpace_8
verify_pc L.device_integer

private def rowCases : List Test.Case := [⟨.eq,0,pc%L.integerRow⟩,⟨.eq,39,pc%L.integerRow⟩,⟨.ne,58,pc%L.padding⟩]

private theorem rowTests : Test.Chain .X1 pc%L.integerRow pc%L.checkIntegerRow_16 rowCases := by
  test_chain L.checkIntegerRow_16 to L.integerRow

theorem row (m : CPU.State) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12) pc%L.checkIntegerRow m = exec g pc%L.padding t ∧ Frame m t [.X30] := by
  execute_pc L.checkIntegerRow .. L.checkIntegerRow_4
  split
  · exact ⟨_, _, by omega, rfl, Frame.refl.cmp⟩
  execute_pc L.checkIntegerRow_8 .. L.checkIntegerRow_12
  split
  · exact ⟨_, _, by omega, rfl, Frame.refl.cmp.cmp⟩
  let a := compared (compared m .X13 0) .X3 0
  obtain ⟨g, t, lo, kept, run⟩ := rowTests.run a (gas+2)
  have fr : Frame m t [.X30] := Frame.refl.cmp.cmp.trans (kept.weaken (by decide))
  change exec (gas+8) pc%L.checkIntegerRow_16 a = _ at run
  rw [run]
  have pc : Test.select pc%L.integerRow (a.get .X1) rowCases = pc%L.padding ∨ Test.select pc%L.integerRow (a.get .X1) rowCases = pc%L.integerRow := by
    simp only [Test.select, rowCases]; repeat' first | split | simp
  rcases pc with eq | eq
  · rw [eq]; exact ⟨g,t,by omega,rfl,fr⟩
  · obtain ⟨j, rfl⟩ := splitGas g 2
    rw [eq, more (step%L.integerRow _), more (step%L.device_integer _)]
    rw [show CPU.returnPC (t.put .X30 pc%L.padding) .X30 = pc%L.padding by simp [CPU.returnPC, get_put]; rfl]
    exact ⟨j,_,by omega,rfl,fr.put (by decide)⟩

abbrev digitRegs : List XReg := [.X0,.X16,.X20,.X21,.X22,.X27,.X28,.X30]

theorem magnitude (ready : Ready m str) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+154) pc%L.writeSign_4 m = output (encoded str) (exec g pc%L.numberSpace t) ∧ Frame m t digitRegs := by
  let a := compared m .X15 2
  have fr : Frame m a [] := Frame.refl.cmp
  execute_pc L.writeSign_4 .. L.writeSign_8
  cases ready with
  | @integer n k kind small w bound value power =>
    rw [ite_eq_left (by rw [compared_eq, kind]; rfl)]
    let b := a.put .X30 pc%L.numberSpace
    have link : Frame m b [.X30] := (fr.weaken (by decide)).put (by decide)
    obtain ⟨j, fuel⟩ : ∃ j, gas ≤ j ∧ gas+152 = j+2+9*(k+1)+1 := ⟨gas+149-9*(k+1), by omega⟩
    obtain ⟨t, trace, ft⟩ := Display.digits j small w bound
      ((link.reg _ (by decide)).trans value) ((link.reg _ (by decide)).trans power)
    have run := congrFun trace none
    rw [Trace.normal, segment_none, segment_none,
      show CPU.returnPC b .X30 = pc%L.numberSpace by simp [CPU.returnPC, b, get_put]; rfl] at run
    rw [fuel.2, more (step%L.integerPart _)]
    exact ⟨j,t,fuel.1,run,(link.weaken (by decide)).trans (ft.weaken (by decide))⟩
  | float kind out =>
    rw [ite_eq_right (by rw [compared_eq, beq_iff_eq]; exact kind), more (step%L.writeSign_12 _)]
    let b := a.put .X30 pc%L.writeSign_16
    have link : Frame m b [.X30] := (fr.weaken (by decide)).put (by decide)
    have buf := out.frame link
    obtain ⟨g, t, lo, trace, ft⟩ := Format.putMagnitude buf.endAt buf.bytes buf.nonempty buf.bound (gas+1)
    have run := congrFun trace none
    obtain ⟨j, rfl⟩ := splitGas g 1
    rw [Trace.normal, segment_none, segment_none,
      show CPU.returnPC b .X30 = pc%L.writeSign_16 by simp [CPU.returnPC, b, get_put]; rfl, more (step%L.writeSign_16 _)] at run
    exact ⟨j,t,by omega,run,(link.weaken (by decide)).trans (ft.weaken (by decide))⟩

private theorem writeSign {b : UInt8} (val : m.get .X0 = CPU.widen b) (gas : Nat) :
    ∃ t, exec (gas+2) pc%L.writeSign m = output [b] (exec gas pc%L.writeSign_4 t) ∧ Frame m t [.X0,.X30] := by
  let a := m.put .X30 pc%L.writeSign_4
  have fr : Frame m a [.X30] := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = pc%L.writeSign_4 := by simp [CPU.returnPC, a, get_put]; rfl
  have ch : CPU.byte (a.get .X0) = b := by rw [fr.reg _ (by decide), val, byte_widen]
  rw [more (step%L.writeSign _), device_put, ch, link]
  exact ⟨a,rfl,fr.weaken (by decide)⟩

private theorem sign {neg : Bool} (val : m.get .X23 = Packed.signWord neg) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) pc%L.padding_8 m = output (encoded (if neg then "-" else " "))
      (exec g pc%L.writeSign_4 t) ∧ Frame m t [.X0,.X30] := by
  let a := compared (m.put .X0 32) .X23 0
  have fr : Frame m a [.X0,.X30] := (Frame.refl.put (by decide)).cmp
  execute_pc L.padding_8 .. L.padding_16
  cases neg with
  | false =>
    rw [ite_eq_left (by simp [compared_eq, get_put, val, Packed.signWord])]
    obtain ⟨t, run, ft⟩ := writeSign (m := a) (b := 32) (by simp [a, get_compared, get_put]; rfl) (gas+1)
    exact ⟨gas+1, t, by omega, run, fr.trans ft⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq, get_put, val, Packed.signWord]), more (step%L.padding_20 _)]
    obtain ⟨t, run, ft⟩ := writeSign (m := a.put .X0 45) (b := 45) (by simp [get_put]; rfl) gas
    exact ⟨gas, t, by omega, run, (fr.put (by decide)).trans ft⟩

private theorem space : Message pc%L.numberSpace pc%L.numberSpace_8 [32] := by emit_bytes

theorem writeNumber (sg : m.get .X23 = Packed.signWord v.negative) (ready : Ready m v.magnitudeText)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+164) pc%L.padding_8 m = output (encoded v.text) (exec g pc%L.printFirst t) ∧
      Frame m t digitRegs := by
  obtain ⟨g, a, lo, first, fr⟩ := sign sg (gas+158)
  obtain ⟨j, rfl⟩ := splitGas g 154
  obtain ⟨l, b, low, second, fb⟩ := magnitude (ready.keep fr) j
  obtain ⟨u, rfl⟩ := splitGas l 4
  obtain ⟨t, ft, last⟩ := space.frame b (u+1)
  change exec (u+4) pc%L.numberSpace b = _ at last
  rw [first, second, last, more (step%L.numberSpace_8 _), Value.text, encoded_append, encoded_append]
  exact ⟨u, t, by omega, by rw [output_append, output_append]; rfl, ((fr.weaken (by decide)).trans fb).trans (ft.weaken (by decide))⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
