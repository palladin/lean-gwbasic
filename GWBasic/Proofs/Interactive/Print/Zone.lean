import GWBasic.Proofs.Interactive.Control.State

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {m : CPU.State} {col : Nat}

verify_pc L.comma .. L.zoneNewline_4

private theorem blanks (n : Nat) :
    encoded (String.ofList (List.replicate n ' ')) = List.replicate n 32 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, String.ofList_append, encoded_append, ih]
    rfl

private theorem space : Message pc%L.zoneSpace pc%L.zoneSpace_8 [32] := by emit_bytes

private theorem pad (k : Nat) (small : col + k ≤ 56)
    (column : m.get .X13 = .ofNat 64 col) (target : m.get .X19 = .ofNat 64 (col + k)) (gas : Nat) :
    ∃ t, exec (gas+3+6*k) pc%L.zoneCheck m = output (List.replicate k 32) (exec gas pc%L.separator t) ∧
      Frame m t [.X0,.X13,.X30] ∧ t.get .X13 = .ofNat 64 (col+k) := by
  induction k generalizing m col with
  | zero =>
    execute_pc L.zoneCheck .. L.zoneCheck_4
    rw [ite_eq_right (by simp [compared_ge, target, column]), more (step%L.zoneCheck_8 _)]
    exact ⟨_,rfl,Frame.refl.cmp,column⟩
  | succ k ih =>
    let a := compared m .X13 (m.get .X19)
    obtain ⟨b, fb, ws⟩ := space.frame a (gas+3+6*k+1)
    change exec (gas+3+6*k+4) pc%L.zoneSpace a = _ at ws
    let c := b.put .X13 (b.get .X13 + 1)
    have fc : Frame m c [.X0,.X13,.X30] :=
      (Frame.refl.cmp.trans (fb.weaken (by decide))).put (by decide)
    have step : c.get .X13 = .ofNat 64 (col+1) := by
      simp [c, get_put, fb.reg .X13 (by decide), a, get_compared, column, BitVec.ofNat_add]
    have endAt : c.get .X19 = .ofNat 64 (col+1+k) := by
      rw [fc.reg _ (by decide), target, show col+1+k = col+(k+1) by omega]
    obtain ⟨t,run,ft,last⟩ := ih (by omega) step endAt
    rw [Nat.mul_succ, ← Nat.add_assoc]
    execute_pc L.zoneCheck .. L.zoneCheck_4
    rw [BitVec.shiftLeft_zero, ite_eq_left (by
      rw [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, column, target,
        Store.ofNat_ge (by omega) (by omega)]; omega), ws, more (step%L.zoneSpace_8 _), run]
    exact ⟨t,rfl,fc.trans ft,by rw [last, show col+1+k = col+(k+1) by omega]⟩

abbrev zoneRegs : List XReg := [.X0,.X13,.X19,.X28,.X30]

private theorem nextZone (small : col < 56) (column : m.get .X13 = .ofNat 64 col) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+93) pc%L.comma_8 m = output (encoded (Spec.zone col).1) (exec g pc%L.separator t) ∧
      Frame m t zoneRegs ∧ t.get .X13 = .ofNat 64 (Spec.zone col).2 := by
  let stop := 14 * (col / 14 + 1)
  have size : stop ≤ 56 ∧ col ≤ stop ∧ stop ≤ col+14 := by unfold stop; omega
  let a := (m.put .X0 14).put .X19 (m.get .X13 / 14)
  let b := (a.put .X19 (a.get .X19 + 1)).put .X0 14
  let c := b.put .X19 (b.get .X19 * b.get .X0)
  have fc : Frame m c [.X0,.X19] :=
    ((((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)
  have div : a.get .X19 = .ofNat 64 (col / 14) := by
    simp only [a, get_put, ite_true, column]
    exact Display.divNat (by omega) (by decide : 14 < 2^64)
  have dest : c.get .X19 = .ofNat 64 (col+(stop-col)) := by
    rw [show col+(stop-col)=stop by omega]
    simp [c, b, get_put, div, stop, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_comm]
  obtain ⟨j, fuel, cost⟩ : ∃ j, gas ≤ j ∧ gas+93 = j+3+6*(stop-col)+6 :=
    ⟨gas+84-6*(stop-col), by omega, by omega⟩
  obtain ⟨t,run,ft,last⟩ := pad (stop-col) (by omega) ((fc.reg _ (by decide)).trans column) dest j
  rw [cost, Spec.zone, ite_eq_right (by omega)]
  dsimp only
  rw [blanks]
  execute_pc L.comma_8 .. L.comma_28
  simp only [get_put, reduceCtorEq, ite_false, ite_true]
  simp [c, b, a, get_put] at run
  rw [show col+(stop-col)=stop by omega] at last
  exact ⟨j,t,fuel,run,(fc.weaken (by decide)).trans (ft.weaken (by decide)),last⟩

theorem zone (ok : col ≤ 80) (column : m.get .X13 = .ofNat 64 col) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+95) pc%L.comma m = output (encoded (Spec.zone col).1) (exec g pc%L.separator t) ∧
      Frame m t zoneRegs ∧ t.get .X13 = .ofNat 64 (Spec.zone col).2 ∧ (Spec.zone col).2 ≤ 80 := by
  let a := compared m .X13 56
  have cmp : Frame m a zoneRegs := Frame.refl.cmp
  have test : a.ge = true ↔ 56 ≤ col := by
    rw [compared_ge, decide_eq_true_eq, column]
    exact Store.ofNat_ge (by decide : 56 < 2^64) (by omega)
  execute_pc L.comma .. L.comma_4
  by_cases high : col ≥ 56
  · rw [ite_eq_left (test.mpr high), more (step%L.zoneNewline _)]
    obtain ⟨t,run,ft,last⟩ := Display.newline (a.put .X30 pc%L.zoneNewline_4) (gas+83)
    have back : CPU.returnPC (a.put .X30 pc%L.zoneNewline_4) .X30 = pc%L.zoneNewline_4 := by simp [CPU.returnPC, get_put]; rfl
    rw [back, more (step%L.zoneNewline_4 _)] at run
    rw [Spec.zone, ite_eq_left high]
    exact ⟨_, t, by omega, run, (cmp.put (by decide)).trans (ft.weaken (by decide)), last, by decide⟩
  rw [ite_eq_right (mt test.mp high)]
  obtain ⟨g,t,fuel,run,ft,last⟩ := nextZone (by omega) ((show Frame m a [] from Frame.refl.cmp).reg
    .X13 (by decide) |>.trans column) gas
  refine ⟨g,t,fuel,run,cmp.trans ft,last,?_⟩
  rw [Spec.zone,ite_eq_right high]
  dsimp only
  omega

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
