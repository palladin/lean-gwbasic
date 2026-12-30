import GWBasic.Proofs.Interactive.Conversion.Convert

/-! A pair of BL instructions invokes convert and checkValue at
every conversion site, including the integer check for CLS. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc L.clsMode_4 .. L.clsMode_8
verify_pc L.assignConvert .. L.assignConvert_4

abbrev callRegs : List XReg := .X30 :: regs

structure Calls (pc mid dst : Int64) : Prop where
  first : ∀ gas s, exec (gas+1) pc s = exec gas pc%L.convert (s.put .X30 mid.toUInt64.toBitVec)
  second : ∀ gas s, exec (gas+1) mid s = exec gas pc%L.checkValue (s.put .X30 dst.toUInt64.toBitVec)

theorem cls : Calls pc%L.clsMode_4 pc%L.clsMode_8 pc%L.clsMode_12 :=
  ⟨fun _ _ => more (step%L.clsMode_4 _), fun _ _ => more (step%L.clsMode_8 _)⟩

theorem store : Calls pc%L.assignConvert pc%L.assignConvert_4 pc%L.assignConvert_8 :=
  ⟨fun _ _ => more (step%L.assignConvert _), fun _ _ => more (step%L.assignConvert_4 _)⟩

theorem Calls.run {pc mid dst : Int64} (c : Calls pc mid dst) (h : Holds s v)
    (dest : s.get .X8 = width kind) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+364) pc s = exec g (exitPC (v.coerceTo kind) dst) t ∧
      Frame s t callRegs ∧ Result t (v.coerceTo kind) := by
  let a := s.put .X30 mid.toUInt64.toBitVec
  have link : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, u, addr, fuel, run, fr, out⟩ := convert (h.frame link)
    ((link.reg _ (by decide)).trans dest) (gas+12)
  have prior : Frame s u callRegs := (link.weaken (by decide)).trans (fr.weaken (by decide))
  rw [show CPU.returnPC a .X30 = mid by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at out
  rw [c.first, run]
  rcases out with ⟨rfl, stage⟩ | ⟨rfl, bad⟩
  · obtain ⟨j, rfl⟩ := splitGas g 12
    let b := u.put .X30 dst.toUInt64.toBitVec
    have post : Frame u b [.X30] := Frame.refl.put (by decide)
    obtain ⟨l, t, enough, done, ft, result⟩ := checkValue (stage.frame post) j
    rw [show CPU.returnPC b .X30 = dst by unfold CPU.returnPC b; rw [get_put, ite_eq_left rfl]] at done
    exact ⟨l, t, by omega, (c.second _ _).trans done,
      prior.trans ((post.weaken (by decide)).trans (ft.weaken (by decide))), result⟩
  · rw [bad]
    exact ⟨g, u, by omega, rfl, prior, .inl rfl⟩

end Conversion
end_images

namespace Conversion

verify_pc L.popOperator_52 .. L.popOperator_56

theorem atom : Calls pc%L.popOperator_52 pc%L.popOperator_56 pc%L.popOperator_60 :=
  ⟨fun _ _ => more (step%L.popOperator_52 _), fun _ _ => more (step%L.popOperator_56 _)⟩

end Conversion

namespace Scan.Extended.Conversion

verify_text L.numericPop_28 .. L.numericPop_32

theorem atom : Calls textpc%L.numericPop_28 textpc%L.numericPop_32 textpc%L.numericPop_36 :=
  ⟨fun _ _ => more (textstep%L.numericPop_28 _), fun _ _ => more (textstep%L.numericPop_32 _)⟩

end Scan.Extended.Conversion

end GWBasic.Proofs.Interactive.Entry
