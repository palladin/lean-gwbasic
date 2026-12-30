import GWBasic.Proofs.Interactive.Conversion.Calls
import GWBasic.Proofs.Text.Warning

/-! The two inlined overflow handlers are checked separately against
their linked device calls. Both restore the largest single with the
original sign and reset the output column. -/

namespace GWBasic.Proofs.Interactive.Entry

namespace Conversion
abbrev Outcome := Scan.Outcome
end Conversion

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

open GWBasic.Core

abbrev warnRegs : List XReg := [.X0,.X13,.X14,.X17]

def SetMax (pc dst : Int64) (cost : Nat) : Prop :=
  ∀ {s : CPU.State} {neg : Bool}, Carry s neg → ∀ gas : Nat,
    ∃ t, exec (gas+cost) pc s = exec gas dst t ∧ Frame s t warnRegs ∧
      t.get .X13 = 0 ∧ Holds t (largest .single neg)

private theorem largestHolds (code : s.get .X15 = 4) (sign : s.get .X23 = signWord neg)
    (exp : s.get .X14 = 255) (mag : s.get .X17 = 4294967040) :
    Holds s (largest .single neg) := by
  cases neg <;> exact ⟨sign, code, exp, by rw [mag]; rfl⟩

def CheckCarry (pc msg dst : Int64) : Prop :=
  ∀ gas s, exec (gas+2) pc s =
    exec gas (if s.get .X14 < 256 then dst else msg) (compared s .X14 256)

abbrev deliveryRegs : List XReg := .X13 :: callRegs

inductive Delivery (s t : CPU.State) (dst : Int64) (gas : Nat) (run : Outcome) :
    Evaluation Value → Prop where
  | ok {v : Value} (fr : Frame s t callRegs) (val : Holds t v) (step : run = exec gas dst t) :
      Delivery s t dst gas run (.ok v)
  | error (fr : Frame s t callRegs) (step : run = exec gas pc%L.overflow t) :
      Delivery s t dst gas run (.error .overflow)
  | warning {v : Value} (fr : Frame s t deliveryRegs) (column : t.get .X13 = 0)
      (val : Holds t v) (step : run = Spec.emit "Overflow\r\n" (exec gas dst t)) :
      Delivery s t dst gas run (.overflow (.ok v))

structure Site (pc dst : Int64) where
  mid : Int64
  check : Int64
  msg : Int64
  saturate : Int64
  cost : Nat
  bound : cost ≤ 7
  calls : Calls pc mid check
  carry : CheckCarry check msg dst
  message : Message msg saturate "Overflow\r\n".toUTF8.data.toList
  finish : SetMax saturate dst cost

theorem Site.run {pc dst} (site : Site pc dst) (h : Holds s v)
    (dest : s.get .X8 = width kind) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Delivery s t dst g (exec (gas+403) pc s) (v.coerceTo kind) := by
  obtain ⟨l, u, fuel, run, fr, out⟩ := site.calls.run h dest (gas+39)
  rw [run]
  generalize v.coerceTo kind = result at out ⊢
  rcases out with rfl | checked
  · exact ⟨l, u, by omega, .error fr rfl⟩
  obtain ⟨k, rfl⟩ := splitGas l 2
  let a := compared u .X14 256
  have cmp : Frame u a [] := Frame.refl.cmp
  cases checked with
  | ordinary val fit =>
    simp only [exitPC]
    rw [site.carry, ite_eq_left fit]
    exact ⟨k, a, by omega, .ok (fr.trans (cmp.weaken (by decide))) (val.frame cmp) rfl⟩
  | carry c =>
    simp only [exitPC]
    rw [site.carry, ite_eq_right (by rw [c.exponent]; decide)]
    have cost := site.bound
    obtain ⟨j, rfl⟩ : ∃ j, k = j+site.cost+30 := ⟨k-(site.cost+30), by omega⟩
    obtain ⟨b, fb, put⟩ := site.message.frame a (j+site.cost)
    obtain ⟨t, done, ft, col, val⟩ := site.finish ((c.frame cmp).frame fb) j
    rw [done] at put
    exact ⟨j, t, by omega, .warning ((fr.weaken (by decide)).trans
      ((cmp.weaken (by decide)).trans ((fb.weaken (by decide)).trans (ft.weaken (by decide)))))
      col val put⟩

end Conversion
end_images


namespace Conversion
open AArch64

verify_pc L.popOperator_60 .. L.popOperator_64
verify_pc L.popOperator_148 .. L.popOperator_172
verify_pc L.assignConvert_8 .. L.assignConvert_12
verify_pc L.assignConvert_96 .. L.assignConvert_116

set_option maxHeartbeats 1500000 in
theorem atomMessage : Message pc%L.popOperator_68 pc%L.popOperator_148 "Overflow\r\n".toUTF8.data.toList := by emit_bytes

set_option maxHeartbeats 1500000 in
theorem storeMessage : Message pc%L.assignConvert_16 pc%L.assignConvert_96 "Overflow\r\n".toUTF8.data.toList := by emit_bytes

macro "set_max " lo:ident " .. " hi:ident : tactic => `(tactic| (
  intro s neg c gas
  execute_pc $lo:ident .. $hi:ident
  refine ⟨_, rfl, ?_, ?_, largestHolds ?_ ?_ ?_ ?_⟩
  · keep_registers
  all_goals simp [get_put, c.code, c.sign]))

theorem atomMax : SetMax pc%L.popOperator_148 pc%L.atomEnd 7 := by set_max L.popOperator_148 .. L.popOperator_172
theorem storeMax : SetMax pc%L.assignConvert_96 pc%L.storePacked 6 := by set_max L.assignConvert_96 .. L.assignConvert_116

macro "test_carry " x:term:max y:term:max : tactic => `(tactic| (
  intro gas s
  rw [more ($x _), more ($y _)]
  simp [compared_ge, BitVec.le_def, BitVec.lt_def]))

theorem atomCheck : CheckCarry pc%L.popOperator_60 pc%L.popOperator_68 pc%L.atomEnd := by test_carry step%L.popOperator_60 step%L.popOperator_64
theorem storeCheck : CheckCarry pc%L.assignConvert_8 pc%L.assignConvert_16 pc%L.storePacked := by test_carry step%L.assignConvert_8 step%L.assignConvert_12

def atomSite : Site pc%L.popOperator_52 pc%L.atomEnd :=
  ⟨pc%L.popOperator_56, pc%L.popOperator_60, pc%L.popOperator_68, pc%L.popOperator_148, 7, by decide, atom, atomCheck, atomMessage, atomMax⟩

def storeSite : Site pc%L.assignConvert pc%L.storePacked :=
  ⟨pc%L.assignConvert_4, pc%L.assignConvert_8, pc%L.assignConvert_16, pc%L.assignConvert_96, 6, by decide, store, storeCheck, storeMessage, storeMax⟩

end Conversion

namespace Scan.Extended.Conversion
open AArch64

verify_text L.numericPop_36 .. L.numericPop_40
verify_text L.numericPop_124 .. L.numericPop_148
verify_text L.assignConvert_8 .. L.assignConvert_12
verify_text L.assignConvert_96 .. L.assignConvert_116

set_option maxHeartbeats 1500000 in
theorem atomMessage : Message textpc%L.numericPop_44 textpc%L.numericPop_124 "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

set_option maxHeartbeats 1500000 in
theorem storeMessage : Message textpc%L.assignConvert_16 textpc%L.assignConvert_96 "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

theorem atomMax : SetMax textpc%L.numericPop_124 textpc%L.atomEnd 7 := by
  intro s neg c gas
  scan_pc L.numericPop_124 .. L.numericPop_148
  refine ⟨_, rfl, ?_, ?_, largestHolds ?_ ?_ ?_ ?_⟩
  · keep_registers
  all_goals simp [get_put, c.code, c.sign]

theorem storeMax : SetMax textpc%L.assignConvert_96 textpc%L.storePacked 6 := by
  intro s neg c gas
  scan_pc L.assignConvert_96 .. L.assignConvert_116
  refine ⟨_, rfl, ?_, ?_, largestHolds ?_ ?_ ?_ ?_⟩
  · keep_registers
  all_goals simp [get_put, c.code, c.sign]


theorem atomCheck : CheckCarry textpc%L.numericPop_36 textpc%L.numericPop_44 textpc%L.atomEnd := by
  intro gas s
  rw [more (textstep%L.numericPop_36 _),more (textstep%L.numericPop_40 _)]
  simp [compared_ge, BitVec.le_def, BitVec.lt_def]
theorem storeCheck : CheckCarry textpc%L.assignConvert_8 textpc%L.assignConvert_16 textpc%L.storePacked := by
  intro gas s
  rw [more (textstep%L.assignConvert_8 _),more (textstep%L.assignConvert_12 _)]
  simp [compared_ge, BitVec.le_def, BitVec.lt_def]

def atomSite : Site textpc%L.numericPop_28 textpc%L.atomEnd :=
  ⟨textpc%L.numericPop_32, textpc%L.numericPop_36, textpc%L.numericPop_44, textpc%L.numericPop_124, 7, by decide, atom, atomCheck, atomMessage, atomMax⟩

def storeSite : Site textpc%L.assignConvert textpc%L.storePacked :=
  ⟨textpc%L.assignConvert_4, textpc%L.assignConvert_8, textpc%L.assignConvert_16, textpc%L.assignConvert_96, 6, by decide, store, storeCheck, storeMessage, storeMax⟩

end Scan.Extended.Conversion

end GWBasic.Proofs.Interactive.Entry
