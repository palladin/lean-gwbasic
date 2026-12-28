import GWBasic.Proofs.Interactive.Control.State

/-! The PRINT column ranges from zero to eighty. Exactly eighty
requests a different final newline from zero. The machine subtracts
whole rows to implement the remainder in Spec.place. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {m : CPU.State} {col len n : Nat} {pc : Int64}

verify_pc L.beginItem .. L.itemReady

def margin (col : Nat) := if col = 80 then 0 else col

def wrap (col len : Nat) := 0 < col ∧ 80 < col+len
instance (col len : Nat) : Decidable (wrap col len) := by unfold wrap; infer_instance

def line (col len : Nat) : List UInt8 := if wrap col len then [13,10] else []

def startColumn (col len : Nat) := if wrap col len then 0 else col

def before (col len : Nat) : List UInt8 := if len = 0 then [] else line (margin col) len

def after (col len : Nat) : Nat :=
  if len = 0 then col else (startColumn (margin col) len + len - 1) % 80 + 1

theorem after_bound (h : col ≤ 80) (len : Nat) : after col len ≤ 80 := by
  unfold after; split <;> omega

theorem place (col : Nat) (str : String) :
    encoded (Spec.place col str).1 = before col str.length ++ encoded str ∧
    (Spec.place col str).2 = after col str.length := by
  by_cases empty : str.length = 0
  · have eq : str = "" := by simpa using empty
    subst str; exact ⟨rfl,rfl⟩
  have ne : str.isEmpty = false := by simpa using empty
  rw [Spec.place, ite_eq_right (by simp [ne]), before, after, ite_eq_right empty, ite_eq_right empty]
  dsimp only
  rw [encoded_append]
  by_cases full : col = 80
  · subst col
    simp [margin, startColumn, line, wrap]; rfl
  by_cases w : wrap col str.length
  · have lt := w.1
    have le := w.2
    simp [margin, full, startColumn, line, wrap, lt, le]; rfl
  · simp [margin, full, startColumn, line, w, show ¬(0 < col ∧ 80 < col + str.length) from w]; rfl

abbrev itemRegs : List XReg := [.X0,.X13,.X20,.X28,.X30]

private theorem reduce (k : Nat) (pos : 0 < n) (bound : n ≤ 80*(k+1)) (small : n ≤ 400)
    (value : m.get .X13 = .ofNat 64 n) (back : m.get .X28 = pc.toUInt64.toBitVec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+3+4*k) pc%L.wrap m = exec g pc t ∧
      Frame m t [.X13] ∧ t.get .X13 = .ofNat 64 ((n-1)%80+1) := by
  induction k generalizing n m
  all_goals
    have test : (!(compared m .X13 81).ge) = true ↔ n ≤ 80 := by
      rw [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, value]
      change ¬BitVec.ofNat 64 81 ≤ .ofNat 64 n ↔ _
      rw [Store.ofNat_ge (by decide) (by omega)]; omega
    by_cases low : n ≤ 80
    · rw [Nat.add_right_comm gas 3]
      execute_pc L.wrap .. L.wrap_4
      rw [ite_eq_left (test.mpr low), more (step%L.itemReady _)]
      have ret : CPU.returnPC (compared m .X13 81) .X28 = pc := by
        rw [CPU.returnPC, get_compared, back]
      rw [ret, show (n-1)%80+1 = n by omega]
      exact ⟨_, _, by omega, rfl, Frame.refl.cmp, value⟩
    try omega
  rename_i k ih
  rw [Nat.mul_succ, ← Nat.add_assoc]
  execute_pc L.wrap .. L.wrap_4
  rw [ite_eq_right (mt test.mp low)]
  execute_pc L.wrap_8 .. L.wrap_12
  let a := (compared m .X13 81).put .X13 (m.get .X13 - 80)
  have fr : Frame m a [.X13] := Frame.refl.cmp.put (by decide)
  have num : a.get .X13 = .ofNat 64 (n-80) := by
    simp only [a, get_put, ite_true, value, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (2^64-80+n%2^64)%2^64 = (n-80)%2^64
    omega
  obtain ⟨g, t, fuel, step, ft, out⟩ := ih (by omega : 0 < n-80) (by omega) (by omega)
    num ((fr.reg _ (by decide)).trans back)
  rw [get_compared, step, show (n-1)%80+1 = (n-80-1)%80+1 by omega]
  exact ⟨g,t,fuel,rfl,fr.trans ft,out⟩

private theorem columns (ok : col ≤ 80) (pos : 0 < len) (le : len ≤ 255)
    (column : m.get .X13 = .ofNat 64 col) (width : m.get .X6 = .ofNat 64 len)
    (back : m.get .X28 = pc.toUInt64.toBitVec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+20) pc%L.reserveColumns m = exec g pc t ∧
      Frame m t itemRegs ∧ t.get .X13 = .ofNat 64 ((col+len-1)%80+1) := by
  let a := m.put .X13 (m.get .X13 + m.get .X6)
  have fr : Frame m a [.X13] := Frame.refl.put (by decide)
  have sum : a.get .X13 = .ofNat 64 (col+len) := by simp [a, get_put, column, width, BitVec.ofNat_add]
  obtain ⟨g, t, lo, run, ft, out⟩ := reduce 4 (by omega) (by omega) (by omega) sum
    ((fr.reg _ (by decide)).trans back) gas
  rw [more (step%L.reserveColumns _), BitVec.shiftLeft_zero]
  exact ⟨g, t, lo, run, (fr.trans ft).weaken (by decide), out⟩

private theorem crlf : Message pc%L.checkMargin_20 pc%L.checkMargin_36 [13,10] := by emit_bytes

private theorem checkMargin (ok : col ≤ 80) (pos : 0 < len) (le : len ≤ 255)
    (column : m.get .X13 = .ofNat 64 col) (width : m.get .X6 = .ofNat 64 len)
    (back : m.get .X28 = pc.toUInt64.toBitVec) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+32) pc%L.checkMargin m = output (line col len) (exec g pc t) ∧
      Frame m t itemRegs ∧ t.get .X13 = .ofNat 64 ((startColumn col len+len-1)%80+1) := by
  execute_pc L.checkMargin .. L.checkMargin_4
  have zero : (compared m .X13 0).equal = true ↔ col = 0 := by
    rw [compared_eq, beq_iff_eq, column]
    exact Store.ofNat_eq (by omega) (by decide : 0 < 2^64)
  have cmp : Frame m (compared m .X13 0) [] := Frame.refl.cmp
  by_cases z : col = 0
  · have no : ¬wrap col len := fun w => by have := w.1; omega
    rw [ite_eq_left (zero.mpr z), line, startColumn, ite_eq_right no, ite_eq_right no]
    obtain ⟨g, t, fuel, run, ft, out⟩ := columns ok pos le ((cmp.reg _ (by decide)).trans column)
      ((cmp.reg _ (by decide)).trans width) ((cmp.reg _ (by decide)).trans back) (gas+10)
    exact ⟨g, t, by omega, run, (cmp.weaken (by decide)).trans ft, out⟩
  rw [ite_eq_right (mt zero.mp z)]
  execute_pc L.checkMargin_8 .. L.checkMargin_16
  let a := compared ((compared m .X13 0).put .X20 (m.get .X13+m.get .X6)) .X20 81
  have fr : Frame m a [.X20] := (Frame.refl.cmp.put (by decide)).cmp
  have sum : a.get .X20 = .ofNat 64 (col+len) := by
    simp [a, get_compared, get_put, column, width, BitVec.ofNat_add]
  have test : a.ge = true ↔ wrap col len := by
    change decide ((81 : Word) ≤ a.get .X20) = true ↔ _
    rw [decide_eq_true_eq, sum]
    change BitVec.ofNat 64 81 ≤ .ofNat 64 (col+len) ↔ _
    rw [Store.ofNat_ge (by decide) (by omega), wrap]; omega
  simp only [get_compared, BitVec.shiftLeft_zero]
  change ∃ g t, _ ∧ exec (gas+27) (if !a.ge then pc%L.reserveColumns else pc%L.checkMargin_20) a = _ ∧ _
  by_cases w : wrap col len
  · rw [test.mpr w, ite_eq_right (by decide), line, startColumn, ite_eq_left w, ite_eq_left w]
    obtain ⟨b, fb, put⟩ := crlf.frame a (gas+21)
    let c := b.put .X13 0
    have fc : Frame m c [.X0,.X13,.X20,.X30] :=
      ((fr.weaken (by decide)).trans (fb.weaken (by decide))).put (by decide)
    obtain ⟨g, t, low, run, ft, out⟩ := columns (col := 0) (by decide) pos le
      (by simp [c, get_put]) ((fc.reg _ (by decide)).trans width) ((fc.reg _ (by decide)).trans back) gas
    change exec (gas+27) pc%L.checkMargin_20 a = _ at put
    rw [put, more (step%L.checkMargin_36 _), run]
    exact ⟨g, t, low, rfl, (fc.weaken (by decide)).trans ft, out⟩
  · rw [ite_eq_left (by simpa using mt test.mp w), line, startColumn, ite_eq_right w, ite_eq_right w]
    obtain ⟨g, t, low, run, ft, out⟩ := columns ok pos le ((fr.reg _ (by decide)).trans column)
      ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans back) (gas+7)
    exact ⟨g, t, by omega, run, (fr.weaken (by decide)).trans ft, out⟩

theorem beginItem (ok : col ≤ 80) (le : len ≤ 255)
    (column : m.get .X13 = .ofNat 64 col) (width : m.get .X6 = .ofNat 64 len)
    (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+38) pc%L.beginItem (m.put .X30 pc.toUInt64.toBitVec) =
      output (before col len) (exec g pc t) ∧ Frame m t itemRegs ∧ t.get .X13 = .ofNat 64 (after col len) := by
  let a := compared ((m.put .X30 pc.toUInt64.toBitVec).put .X28 pc.toUInt64.toBitVec) .X6 0
  have fr : Frame m a itemRegs := ((Frame.refl.put (by decide)).put (by decide)).cmp
  have back : a.get .X28 = pc.toUInt64.toBitVec := by simp [a, get_compared, get_put]
  have first : a.get .X13 = .ofNat 64 col := by simp [a, get_compared, get_put, column]
  have size := (fr.reg .X6 (by decide)).trans width
  have zero : a.equal = true ↔ len = 0 := by
    change (a.get .X6 == 0) = true ↔ _
    rw [beq_iff_eq, size]
    exact Store.ofNat_eq (by omega) (by decide : 0 < 2^64)
  execute_pc L.beginItem .. L.beginItem_8
  simp only [get_put, ite_true]
  change ∃ g t, _ ∧ exec (gas+35) (if a.equal then pc%L.itemReady else pc%L.beginItem_12) a = _ ∧ _
  rw [before, after]
  by_cases z : len = 0
  · rw [ite_eq_left (zero.mpr z), ite_eq_left z, ite_eq_left z, more (step%L.itemReady _)]
    rw [show CPU.returnPC a .X28 = pc by rw [CPU.returnPC, back]]
    exact ⟨gas+34, a, by omega, rfl, fr, first⟩
  rw [ite_eq_right (mt zero.mp z), ite_eq_right z, ite_eq_right z]
  execute_pc L.beginItem_12 .. L.beginItem_16
  let b := compared a .X13 80
  have fb : Frame a b [] := Frame.refl.cmp
  have endLine : b.equal = true ↔ col = 80 := by
    change (b.get .X13 == 80) = true ↔ _
    rw [beq_iff_eq, fb.reg _ (by decide), first]
    exact Store.ofNat_eq (by omega) (by decide : 80 < 2^64)
  by_cases full : col = 80
  · rw [ite_eq_right (by rw [endLine.mpr full]; decide), more (step%L.beginItem_20 _), margin, ite_eq_left full]
    have fc : Frame a (b.put .X13 0) [.X13] := (fb.weaken (by decide)).put (by decide)
    obtain ⟨g, t, low, run, ft, out⟩ := checkMargin (col := 0) (by decide) (by omega) le
      (by simp [get_put]) ((fc.reg _ (by decide)).trans size) ((fc.reg _ (by decide)).trans back) gas
    exact ⟨g, t, low, run, (fr.trans (fc.weaken (by decide))).trans ft, out⟩
  · rw [ite_eq_left (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (mt endLine.mp full)), margin, ite_eq_right full]
    obtain ⟨g, t, low, run, ft, out⟩ := checkMargin ok (by omega) le
      ((fb.reg _ (by decide)).trans first) ((fb.reg _ (by decide)).trans size)
      ((fb.reg _ (by decide)).trans back) (gas+1)
    exact ⟨g, t, by omega, run, (fr.trans (fb.weaken (by decide))).trans ft, out⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
