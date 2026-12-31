import GWBasic.Proofs.Text.Print.Row
import GWBasic.Proofs.Interactive.Display.Measure

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge)

/-! The reservation routine uses a remainder in the range 0 through width minus one. Its column register instead ranges from 1 through width after a nonempty item. -/

section
open Kraken.AArch64 (MachineState XReg)
open Expression.Temps (At)

variable {m u : MachineState} {s t : CPU.State} {gas n : Nat} {cols col len : Nat}

verify_text L.beginItem .. L.beginItem
verify_text L.itemReady .. L.itemReady
verify_text L.reserveItem .. L.reserveItem_32
verify_text L.resetMargin .. L.addWidth_20

abbrev rowRegs : List XReg := [.X0,.X13,.X20,.X22,.X28,.X30]

private theorem arithmetic (range : cols = 40 ∨ cols = 80) (bound : col ≤ 80)
    (small : len ≤ 512) (pos : 0 < len) :
    let a := BitVec.ofNat 64 col + BitVec.ofNat 64 len - 1
    let w := BitVec.ofNat 64 cols
    a - a / w * w + 1 = .ofNat 64 ((col+len-1)%cols+1) := by
  dsimp only
  have sub : BitVec.ofNat 64 (col+len) - 1 = .ofNat 64 (col+len-1) :=
    BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) (by omega)
  rw [←BitVec.ofNat_add,sub]
  let v := col+len-1
  have fit : v < 2^64 := by unfold v;omega
  have div : BitVec.ofNat 64 v / BitVec.ofNat 64 cols = BitVec.ofNat 64 (v / cols) :=
    Entry.Display.Extended.divNat fit (by omega)
  change BitVec.ofNat 64 v - _ * _ + 1 = .ofNat 64 (v%cols+1)
  have size := Nat.mod_add_div v cols
  rw [Nat.mul_comm] at size
  rw [div,←BitVec.ofNat_mul,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
    show v - v/cols*cols = v%cols by omega,BitVec.ofNat_add];rfl

theorem addWidth (h : At n textpc%L.addWidth s m)
    (width : s.get .X22 = .ofNat 64 cols) (pos : s.get .X13 = .ofNat 64 col)
    (count : s.get .X6 = .ofNat 64 len) (range : cols = 40 ∨ cols = 80)
    (bound : col ≤ 80) (small : len ≤ 512) (nonzero : 0 < len) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t rowRegs ∧ At n (CPU.returnPC s .X28) t u ∧
      t.get .X13 = .ofNat 64 ((col+len-1)%cols+1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have trace := steps% L.addWidth .. L.addWidth_20 from s
  obtain ⟨g,u,low,last,kept,eq⟩ := h.walk trace gas
  simp only [CPU.returnPC,get_put,ite_false,reduceCtorEq] at last
  refine ⟨g,_,u,low,?_,last,?_,kept,eq⟩
  · keep_registers
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,width,pos,count,BitVec.shiftLeft_zero]
    exact arithmetic range bound small nonzero

end

/-! The machine emits CR LF only if a nonempty item would cross the margin from a nonzero column below or beyond it. -/

open Entry.Extended.Diagnostic (Message exec more)
open Entry (get_compared)
open Entry.Store (ofNat_eq ofNat_ge)
open Kraken.AArch64 (MachineState XReg)

variable {u : MachineState} {s t : CPU.State} {b : UInt8} {cols col len : Nat}
  {k : Action.Done Unit}

abbrev marginRegs : List XReg := [.X0,.X13,.X20,.X30]

private theorem newline : Message textpc%L.reserveItem_36 textpc%L.resetMargin [13,10] := by
  emit_text_bytes

private theorem past (h : col ≤ 80) (short : len ≤ 512) (range : cols ≤ 80)
    (pos : s.get .X13 = .ofNat 64 col) (width : s.get .X22 = .ofNat 64 cols)
    (count : s.get .X6 = .ofNat 64 len) :
    let a := s.put .X20 (s.get .X13 + (s.get .X6 <<< 0))
    let t := compared a .X20 (a.get .X22)
    (!t.ge || t.equal) = true ↔ col+len ≤ cols := by
  dsimp only
  simp only [compared_ge,compared_eq,get_put,ite_true,reduceCtorEq,ite_false,pos,width,count,BitVec.shiftLeft_zero,
    ←BitVec.ofNat_add,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq,
    ofNat_ge (by omega : cols < 2^64) (by omega : col+len < 2^64),
    ofNat_eq (by omega : col+len < 2^64) (by omega : cols < 2^64)]
  omega

theorem checkMargin (width : s.get .X22 = .ofNat 64 cols) (pos : s.get .X13 = .ofNat 64 col)
    (count : s.get .X6 = .ofNat 64 len) (range : cols = 40 ∨ cols = 80)
    (bound : col ≤ 80) (small : len ≤ 512) (nonzero : 0 < len) :
    ∃ k t, k ≤ 13 ∧ Frame s t marginRegs ∧ t.get .X13 = .ofNat 64 (margin cols col len) ∧
      exec k textpc%L.reserveItem_12 s =
        output (beforeRow cols col len) (exec 0 textpc%L.addWidth t) := by
  let a := compared s .X13 (s.get .X22)
  have full : a.equal = true ↔ col = cols := by
    rw [compared_eq,pos,width,beq_iff_eq];exact ofNat_eq (by omega) (by omega)
  have zero : (a.get .X13 == 0) = true ↔ col = 0 := by
    rw [get_compared,pos,beq_iff_eq];exact ofNat_eq (y:=0) (by omega) (by decide)
  by_cases same : col = cols
  · refine ⟨3,a.put .X13 0,by decide,Frame.refl.cmp.put (by decide),?_,?_⟩
    · simp [get_put,margin,same]
    rw [more (textstep%L.reserveItem_12 _),BitVec.shiftLeft_zero,more (textstep%L.reserveItem_16 a),ite_eq_left (full.mpr same),
      more (textstep%L.resetMargin _)]
    simp [beforeRow,wraps,same,(Nat.ne_of_gt nonzero),output]
  by_cases start : col = 0
  · refine ⟨3,a,by decide,Frame.refl.cmp,?_,?_⟩
    · simp [a,get_compared,pos,margin,wraps,start]
    rw [more (textstep%L.reserveItem_12 _),BitVec.shiftLeft_zero,more (textstep%L.reserveItem_16 a),ite_eq_right (mt full.mp same),
      more (textstep%L.reserveItem_20 a),ite_eq_left (zero.mpr start)]
    simp [beforeRow,wraps,start,(Nat.ne_of_gt nonzero),output]
  let b := a.put .X20 (a.get .X13 + (a.get .X6 <<< 0))
  let t := compared b .X20 (b.get .X22)
  have fr : Frame s t marginRegs := (Frame.refl.cmp.put (by decide)).cmp
  have cmp : (!t.ge || t.equal) = true ↔ col+len ≤ cols := past bound small (by omega) pos width count
  have pre (g : Nat) : exec (g+6) textpc%L.reserveItem_12 s =
      exec g (if !t.ge || t.equal then textpc%L.addWidth else textpc%L.reserveItem_36) t := by
    rw [more (textstep%L.reserveItem_12 s),BitVec.shiftLeft_zero,more (textstep%L.reserveItem_16 a),ite_eq_right (mt full.mp same),
      more (textstep%L.reserveItem_20 a),ite_eq_right (mt zero.mp start),more (textstep%L.reserveItem_24 a),
      more (textstep%L.reserveItem_28 b),BitVec.shiftLeft_zero (b.get .X22),more (textstep%L.reserveItem_32 t)]
  by_cases fits : col+len ≤ cols
  · refine ⟨6,t,by decide,fr,?_,?_⟩
    · simp [t,b,a,get_compared,get_put,pos,margin,wraps,same,Nat.not_lt_of_ge fits]
    rw [pre 0,ite_eq_left (cmp.mpr fits)]
    simp [beforeRow,wraps,Nat.not_lt_of_ge fits,(Nat.ne_of_gt nonzero),output]
  obtain ⟨u,last,run⟩ := newline t 1
  have wrap : wraps cols col len = true := by simp [wraps,same,Nat.pos_of_ne_zero start,Nat.lt_of_not_ge fits]
  refine ⟨13,u.put .X13 0,by decide,(fr.trans (last.weaken (by decide))).put (by decide),?_,?_⟩
  · simp [get_put,margin,wrap]
  rw [pre 7,ite_eq_right (mt cmp.mp fits),beforeRow,ite_eq_right (Nat.ne_of_gt nonzero),ite_eq_left wrap]
  change exec (1+3*([13,10] : List UInt8).length) textpc%L.reserveItem_36 t = _
  rw [run,more (textstep%L.resetMargin _)]

end GWBasic.Proofs.Text.Print
