import GWBasic.Proofs.Text.Print.Table
import GWBasic.Proofs.Interactive.Packed.Scalar

/-! An ASCII byte costs one device call. An extended byte takes at most eight comparisons and three device calls. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more region)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs cs : List UInt8} {b : UInt8} {rs : List XReg}


verify_text L.displayByte_4 .. L.displayByte_12
verify_text L.displayGlyph .. L.displayGlyph_4

private theorem fullBlock : Tree textpc%L.glyph_219 219 0 := glyph_tree L.glyph_219 219 0

private theorem short : ∀ b : UInt8, (glyph b.toNat).length ≤ 3 := by decide +kernel
private theorem ascii : ∀ b : UInt8, b.toNat < 128 → glyph b.toNat = [b] := by decide +kernel

theorem extended (val : s.get .X0 = CPU.widen b) (hi : 128 ≤ b.toNat) :
    ∃ k t, k ≤ 26 ∧ Frame s t [.X0,.X30] ∧
      exec k textpc%L.displayGlyph s = output (glyph b.toNat) (exec 0 textpc%L.displayNext t) := by
  let a := compared s .X0 219
  have fr : Frame s a [.X0,.X30] := Frame.refl.cmp
  have test : a.equal = true ↔ b.toNat = 219 := by
    rw [compared_eq,val]
    exact (by decide +kernel : ∀ c : UInt8, (CPU.widen c == 219) = true ↔ c.toNat = 219) _
  have fit := b.toNat_lt
  have both : ∃ h ≤ 7, Draw (if a.equal then textpc%L.glyph_219 else textpc%L.displayGlyph_8) b.toNat h := by
    by_cases same : b.toNat = 219
    · rw [ite_eq_left (test.mpr same)]
      exact ⟨0,by decide,fullBlock b.toNat (by omega) (by omega) fit⟩
    rw [ite_eq_right (mt test.mp same)]
    exact ⟨7,by decide,glyphTree b.toNat hi (by omega) fit⟩
  obtain ⟨h,le,pick⟩ := both
  obtain ⟨t,last,run⟩ := pick a (val.trans (Entry.Packed.widen_nat _))
  refine ⟨2*h+3*(glyph b.toNat).length+1+1+1,t,by have := short b;omega,fr.trans last,?_⟩
  rw [more (textstep%L.displayGlyph s),more (textstep%L.displayGlyph_4 a),run]

theorem draw (val : s.get .X0 = CPU.widen b) :
    ∃ k t, k ≤ 28 ∧ Frame s t [.X0,.X30] ∧
      exec k textpc%L.displayByte_4 s = output (glyph b.toNat) (exec 0 textpc%L.displayNext t) := by
  let a := compared s .X0 128
  have fr : Frame s a [.X0,.X30] := Frame.refl.cmp
  have test : a.ge = true ↔ 128 ≤ b.toNat := by
    rw [compared_ge,val]
    exact (by decide +kernel : ∀ c : UInt8, decide (128 ≤ CPU.widen c) = true ↔ 128 ≤ c.toNat) _
  by_cases high : 128 ≤ b.toNat
  · obtain ⟨k,t,le,last,run⟩ := extended (s:=a) val high
    refine ⟨k+1+1,t,by omega,fr.trans last,?_⟩
    rw [more (textstep%L.displayByte_4 s),more (textstep%L.displayByte_8 a),ite_eq_left (test.mpr high),run]
  let t := a.put .X30 (textpc%L.displayNext).toUInt64.toBitVec
  have byte : CPU.byte (t.get .X0) = b := by simp [t,a,Entry.get_compared,get_put,val,CPU.byte,CPU.widen]
  have ret : CPU.returnPC t .X30 = textpc%L.displayNext := by simp [CPU.returnPC,t,get_put];rfl
  refine ⟨4,t,by decide,fr.put (by decide),?_⟩
  rw [more (textstep%L.displayByte_4 s),more (textstep%L.displayByte_8 a),ite_eq_right (mt test.mp high),
    more (textstep%L.displayByte_12 a),ascii b (by omega)]
  change Block.exec region (0+1) textpc%L.device_put t = _
  rw [Block.put t 0 (by rfl),byte,ret]
  rfl

end GWBasic.Proofs.Text.Print
