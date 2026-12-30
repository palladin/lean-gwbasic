import GWBasic.Proofs.Interactive.Packed.ReadFloat

/-! A numeric load in the text image must pass the one-byte string test.
The numerical decoder starts after the string fast path. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Packed

open AArch64

verify_text L.readPacked .. L.readPacked_4

theorem readNumber {s : CPU.State} {i : Nat} {v : Spec.Value}
    (gas : Nat) (pc : Int64) (fits : i + bytes v.kind ≤ 65536)
    (len : s.get .X15 = width v.kind) (pos : s.get .X19 = .ofNat 64 i)
    (buf : bytesAt s i (valueBytes v)) :
    ∃ g t, gas ≤ g ∧ segment (gas+59) textpc%L.readPacked (s.put .X30 pc.toUInt64.toBitVec) =
      segment g pc t ∧ Frame s t (.X30 :: loadRegs) ∧ t.get .X19 = .ofNat 64 (i+bytes v.kind) ∧
      Holds t v := by
  let a := compared (s.put .X30 pc.toUInt64.toBitVec) .X15 1
  have link : Frame s a [.X30] := (Frame.refl.put (by decide)).cmp
  obtain ⟨g,t,left,path,keep,idx,val⟩ := readPacked gas fits ((link.reg _ (by decide)).trans len)
    ((link.reg _ (by decide)).trans pos) (buf.same link.mem)
  have ret : CPU.returnPC a .X30 = pc := by
    unfold CPU.returnPC a
    rw [get_compared,get_put,ite_eq_left rfl]
  have wide : width v.kind ≠ 1#64 := by cases v.kind <;> decide
  rw [ret] at path
  refine ⟨g,t,left,?_,(link.weaken (by decide)).trans (keep.weaken (by decide)),idx,val⟩
  scan_segment L.readPacked .. L.readPacked_4
  rw [ite_eq_left (by simp [compared_eq,get_put,len,wide])]
  exact path

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Packed
