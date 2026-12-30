import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Interactive.Assignment.Memory

/-! INPUT and FOR both infer the conversion width from the numeric bank selected in X2. -/

namespace GWBasic.Proofs.Text.Scalar

open AArch64 Interactive
open Entry (Frame get_put compared compared_ge located get_compared)
open Entry.Flow.Assignment (banks)
open Entry.Packed (width)
open Expression (Path extendStep)
variable {s : CPU.State} {i : Fin 26} {kind : Spec.NumericType} {pc dst : Int64}

verify_text L.counterWidth .. L.counterWidth_28
verify_text L.converted .. L.converted

theorem counterWidth (dest : s.get .X2 = .ofNat 64 (slot i kind)) :
    ∃ t, Path 8 textpc%L.counterWidth s (CPU.returnPC s .X30) t ∧
      Frame s t [.X8] ∧ t.get .X8 = width kind := by
  obtain ⟨int,double⟩ := banks dest
  let a := compared (s.put .X8 2) .X2 564
  have fa : Frame s a [.X8] := (Frame.refl.put (by decide)).cmp
  have first := steps% L.counterWidth .. L.counterWidth_8 from s
  have test : (!a.ge) = true ↔ kind = .integer := by
    unfold a
    rw [compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,
      get_put,ite_eq_right (by decide),int]
  by_cases eq : kind = .integer
  · rw [ite_eq_left (test.mpr eq)] at first
    have path := extendStep first (textstep%L.converted a)
    rw [fa.ret] at path
    exact ⟨a,path.extend (by decide),fa,by simp [a,eq,get_put,get_compared];rfl⟩
  rw [ite_eq_right (mt test.mp eq)] at first
  let b := compared (a.put .X8 4) .X2 668
  have fb : Frame s b [.X8] := (fa.put (by decide)).cmp
  have second := steps% L.counterWidth_12 .. L.counterWidth_20 from a
  have check : (!b.ge) = true ↔ kind ≠ .double := by
    unfold b
    rw [compared_ge,Bool.not_eq_true',decide_eq_false_iff_not,get_put,ite_eq_right (by decide),
      fa.reg _ (by decide),double]
  cases kind with
  | integer => contradiction
  | single =>
    rw [ite_eq_left (check.mpr (by decide))] at second
    have path := extendStep (first.add second) (textstep%L.converted b)
    rw [fb.ret] at path
    exact ⟨b,path.extend (by decide),fb,by simp [b,get_put,get_compared];rfl⟩
  | double =>
    rw [ite_eq_right (fun h => check.mp h rfl)] at second
    have path := (first.add second).add (steps% L.counterWidth_24 .. L.counterWidth_28 from b)
    have f : Frame s (b.put .X8 8) [.X8] := fb.put (by decide)
    rw [f.ret] at path
    exact ⟨_,path,f,by simp [get_put];rfl⟩

theorem widthCall (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.counterWidth
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path 9 pc s dst t ∧ Frame s t [.X30,.X8] ∧ t.get .X8 = width kind := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,path,fr,kind⟩ := counterWidth ((fa.reg _ (by decide)).trans dest)
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at path
  exact ⟨t,(Path.step bl plain).add path,(fa.weaken (by decide)).trans (fr.weaken (by decide)),kind⟩

end GWBasic.Proofs.Text.Scalar
