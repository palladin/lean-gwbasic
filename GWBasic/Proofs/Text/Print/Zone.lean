import GWBasic.Proofs.Text.Print.Cost

/-! A comma at columns 0 through 55 emits spaces up to the next multiple of fourteen. The zone calculation is independent of the screen width. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more)
open Entry (get_compared)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


verify_text L.comma .. L.zoneNewline_4

private theorem space : Message textpc%L.zoneSpace textpc%L.zoneSpace_8 [32] := by emit_text_bytes

private theorem zonePad (k : Nat) (small : col + k ≤ 56)
    (column : s.get .X13 = .ofNat 64 col) (target : s.get .X19 = .ofNat 64 (col + k)) (gas : Nat) :
    ∃ t, exec (gas+3+6*k) textpc%L.zoneCheck s = output (List.replicate k 32) (exec gas textpc%L.separator t) ∧
      Frame s t [.X0,.X13,.X30] ∧ t.get .X13 = .ofNat 64 (col+k) := by
  induction k generalizing s col with
  | zero =>
    rw [more (textstep%L.zoneCheck _),more (textstep%L.zoneCheck_4 _)]
    rw [ite_eq_right (by simp [compared_ge, target, column]), more (textstep%L.zoneCheck_8 _)]
    exact ⟨_,rfl,Frame.refl.cmp,column⟩
  | succ k ih =>
    let a := compared s .X13 (s.get .X19)
    obtain ⟨b, fb, ws⟩ := space.frame a (gas+3+6*k+1)
    change exec (gas+3+6*k+4) textpc%L.zoneSpace a = _ at ws
    let c := b.put .X13 (b.get .X13 + 1)
    have fc : Frame s c [.X0,.X13,.X30] :=
      (Frame.refl.cmp.trans (fb.weaken (by decide))).put (by decide)
    have step : c.get .X13 = .ofNat 64 (col+1) := by
      simp [c, get_put, fb.reg .X13 (by decide), a, get_compared, column, BitVec.ofNat_add]
    have endAt : c.get .X19 = .ofNat 64 (col+1+k) := by
      rw [fc.reg _ (by decide), target, show col+1+k = col+(k+1) by omega]
    obtain ⟨t,run,ft,last⟩ := ih (by omega) step endAt
    rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [more (textstep%L.zoneCheck _),more (textstep%L.zoneCheck_4 _)]
    rw [BitVec.shiftLeft_zero, ite_eq_left (by
      rw [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, column, target,
        Entry.Store.ofNat_ge (by omega) (by omega)]; omega), ws, more (textstep%L.zoneSpace_8 _), run]
    exact ⟨t,rfl,fc.trans ft,by rw [last, show col+1+k = col+(k+1) by omega]⟩

abbrev zoneRegs : List XReg := [.X0,.X13,.X19,.X28,.X30]

private theorem nextZone (small : col < 56) (column : s.get .X13 = .ofNat 64 col) :
    ∃ g t, g ≤ 93 ∧ exec g textpc%L.comma_8 s = output (encoded (Spec.zone col).1) (exec 0 textpc%L.separator t) ∧
      Frame s t zoneRegs ∧ t.get .X13 = .ofNat 64 (Spec.zone col).2 := by
  let stop := 14 * (col / 14 + 1)
  have size : stop ≤ 56 ∧ col ≤ stop ∧ stop ≤ col+14 := by unfold stop; omega
  let a := (s.put .X0 14).put .X19 (s.get .X13 / 14)
  let b := (a.put .X19 (a.get .X19 + 1)).put .X0 14
  let c := b.put .X19 (b.get .X19 * b.get .X0)
  have fc : Frame s c [.X0,.X19] :=
    ((((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)
  have div : a.get .X19 = .ofNat 64 (col / 14) := by
    simp only [a, get_put, ite_true, column]
    exact Entry.Display.divNat (by omega) (by decide : 14 < 2^64)
  have dest : c.get .X19 = .ofNat 64 (col+(stop-col)) := by
    rw [show col+(stop-col)=stop by omega]
    simp [c, b, get_put, div, stop, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_comm]
  obtain ⟨t,run,ft,last⟩ := zonePad (stop-col) (by omega) ((fc.reg _ (by decide)).trans column) dest 0
  refine ⟨0+3+6*(stop-col)+6,t,by omega,?_⟩
  rw [Spec.zone, ite_eq_right (by omega)]
  dsimp only
  rw [blanks]
  rw [more (textstep%L.comma_8 _),
    more (textstep%L.comma_12 _),
    more (textstep%L.comma_16 _),
    more (textstep%L.comma_20 _),
    more (textstep%L.comma_24 _),
    more (textstep%L.comma_28 _)]
  simp only [get_put, reduceCtorEq, ite_false, ite_true]
  simp [c, b, a, get_put] at run
  rw [show col+(stop-col)=stop by omega] at last
  exact ⟨run,(fc.weaken (by decide)).trans (ft.weaken (by decide)),last⟩


theorem zone (ok : col ≤ 80) (column : s.get .X13 = .ofNat 64 col) :
    ∃ g t, g ≤ 95 ∧ exec g textpc%L.comma s = output (encoded (Spec.zone col).1) (exec 0 textpc%L.separator t) ∧
      Frame s t zoneRegs ∧ t.get .X13 = .ofNat 64 (Spec.zone col).2 ∧ (Spec.zone col).2 ≤ 80 := by
  let a := compared s .X13 56
  have cmp : Frame s a zoneRegs := Frame.refl.cmp
  have test : a.ge = true ↔ 56 ≤ col := by
    rw [compared_ge, decide_eq_true_eq, column]
    exact Entry.Store.ofNat_ge (by decide : 56 < 2^64) (by omega)
  by_cases high : col ≥ 56
  · obtain ⟨t,run,ft,last⟩ := Entry.Display.Extended.newline (a.put .X30 textpc%L.zoneNewline_4) 1
    have back : CPU.returnPC (a.put .X30 textpc%L.zoneNewline_4) .X30 = textpc%L.zoneNewline_4 := by simp [CPU.returnPC, get_put]; rfl
    rw [back, more (textstep%L.zoneNewline_4 _)] at run
    rw [Spec.zone, ite_eq_left high]
    refine ⟨13,t,by decide,?_, (cmp.put (by decide)).trans (ft.weaken (by decide)), last, by decide⟩
    rw [more (textstep%L.comma _),more (textstep%L.comma_4 _),ite_eq_left (test.mpr high), more (textstep%L.zoneNewline _)]
    exact run
  obtain ⟨g,t,fuel,run,ft,last⟩ := nextZone (by omega) ((show Frame s a [] from Frame.refl.cmp).reg
    .X13 (by decide) |>.trans column)
  refine ⟨g+2,t,by omega,?_,cmp.trans ft,last,?_⟩
  · rw [more (textstep%L.comma _),more (textstep%L.comma_4 _),ite_eq_right (mt test.mp high)];exact run
  rw [Spec.zone,ite_eq_right high]
  dsimp only
  omega


end GWBasic.Proofs.Text.Print
