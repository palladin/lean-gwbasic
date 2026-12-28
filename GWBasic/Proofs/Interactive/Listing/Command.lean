import GWBasic.Proofs.Interactive.Listing.High

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

namespace Listing

verify_pc L.list .. L.listArgument_36
verify_pc L.listFirst .. L.listFirst_16

theorem emptyCheck : Test.Chain .X1 pc%L.listArgument_32 pc%L.listArgument_8 (boundaryTests pc%L.listBegin) := by
  test_chain L.listArgument_8 to L.listArgument_32

theorem leadingDash : Test.Chain .X1 pc%L.listArgument_40 pc%L.listArgument_32 [⟨.eq, 45, pc%L.listRange⟩] := by
  test_chain L.listArgument_32 to L.listArgument_40

theorem middleDash : Test.Chain .X1 pc%L.listFirst_12 pc%L.listFirst_4 [⟨.eq, 45, pc%L.listRange⟩] := by
  test_chain L.listFirst_4 to L.listFirst_12

theorem hyphen {pc dst : Int64} {reserve : Nat} (cur : Cursor stop xs m)
    (test : Test.Chain .X1 dst pc [⟨.eq, 45, pc%L.listRange⟩]) (enough : reserve + 2 ≤ gas) :
    ∃ g t, reserve ≤ g ∧ exec gas pc m = exec g (if head xs = 45 then pc%L.listRange else dst) t ∧
      Frame m t [] ∧ Cursor stop xs t := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  obtain ⟨u, t, lo, run, fr, out⟩ := cur.tests test k
  have cmp : (CPU.widen (head xs) == 45) = true ↔ head xs = 45 := by
    rw [beq_iff_eq]; exact Scan.byte_eq (v := 45)
  simp only [Test.select, Test.Case.holds, cmp] at run
  exact ⟨u, t, by omega, run, fr, out⟩

theorem lowDone {ref : LineRef} (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m) (small : s.work.resolve ref ≤ 65529)
    (value : m.get .X17 = .ofNat 64 (s.work.resolve ref)) (maxVal : m.get .X8 = 65529)
    (enough : 1203803 ≤ gas) :
    Sim (respond s p.line (readTail (some ref) (splitArgs xs).1)) (exec gas pc%L.listFirst m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1
  let a := m.put .X7 (m.get .X17)
  have init : Frame m a [.X7] := Frame.refl.put (by decide)
  have low : a.get .X7 = .ofNat 64 (s.work.resolve ref) := by simp [a, get_put, value]
  obtain ⟨g, t, left, run, fr, next⟩ := hyphen (cur.keep init) middleDash (by omega : 1203800+2 ≤ k)
  have active := (h.keep init).keep fr
  have lo : t.get .X7 = .ofNat 64 (s.work.resolve ref) := (fr.reg _ (by decide)).trans low
  rw [more (step%L.listFirst _), run]
  by_cases sep : head xs = 45
  · rw [ite_eq_left sep]
    exact range correction active next sep small lo
      ((fr.reg _ (by decide)).trans ((init.reg _ (by decide)).trans maxVal)) left
  · obtain ⟨u, rfl⟩ := splitGas g 2
    let b := t.put .X8 (t.get .X7)
    have keep : Frame t b [.X8] := Frame.refl.put (by decide)
    have hi : b.get .X8 = .ofNat 64 (s.work.resolve ref) := by simp [b, get_put, lo]
    rw [noDash (mt (dash cur.ok).mpr sep), ite_eq_right sep, more (step%L.listFirst_12 _), more (step%L.listFirst_16 _)]
    exact beginList correction (active.keep keep) (next.keep keep) small small
      ((keep.reg _ (by decide)).trans lo) hi (by omega)

theorem low (correction : Correction) (h : Status s p stop m) (cur : Cursor stop xs m)
    (maxVal : m.get .X8 = 65529) (enough : 1233650 ≤ gas) :
    Sim (respond s p.line (readLow (splitArgs xs).1)) (exec gas pc%L.listArgument_40 m) := by
  obtain ⟨g, t, left, active, saved, invalid | ⟨ref, y, spec, small, val, after, call⟩⟩ :=
    firstRef.run h cur (by omega : 1203803+29847 ≤ gas)
  · rw [readLow, invalid.1, invalid.2]
    exact correction active (by omega)
  · rw [readLow, spec, call]
    exact lowDone correction active after small val ((saved _ (by decide)).trans maxVal) left

theorem arguments (correction : Correction) (h : Status s p stop m) (cur : Cursor stop xs m)
    (enough : 1246000 ≤ gas) :
    Sim (respond s p.line (Spec.Parser.lineRange (splitArgs xs).1)) (exec gas pc%L.listArgument m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  let a := (m.put .X7 0).put .X8 65529
  have init : Frame m a [.X7,.X8] := by unfold a; keep_registers
  obtain ⟨g, t, left, run, fr, next⟩ := (cur.keep init).testEnd emptyCheck (by omega : 1233652+6 ≤ k)
  have active := (h.keep init).keep fr
  have minVal : t.get .X7 = 0 := by rw [fr.reg _ (by decide)]; simp [a, get_put]
  have maxVal : t.get .X8 = 65529 := by rw [fr.reg _ (by decide)]; simp [a, get_put]
  rw [more (step%L.listArgument _), more (step%L.listArgument_4 _), run]
  by_cases empty : (splitArgs xs).1 = []
  · rw [ite_eq_left empty, empty]
    have step := beginList (r := {}) correction active next (by exact Nat.zero_le _)
      (by exact Nat.le_refl _) minVal maxVal (by omega : 1160007 ≤ g)
    rw [finish, ite_eq_left empty] at step
    exact step
  obtain ⟨u, b, spare, branch, keep, after⟩ := hyphen next leadingDash (by omega : 1233650 + 2 ≤ g)
  rw [ite_eq_right empty, branch]
  by_cases sep : head xs = 45
  · have step := range (a := none) correction (active.keep keep) after sep (by exact Nat.zero_le _)
      ((keep.reg _ (by decide)).trans minVal) ((keep.reg _ (by decide)).trans maxVal) (by omega : 1203800 ≤ u)
    obtain ⟨ys, eq⟩ := (dash cur.ok).mp sep
    rw [ite_eq_left sep, eq, minus]
    rw [eq] at step
    exact step
  · rw [ite_eq_right sep, startLow empty (mt (dash cur.ok).mpr sep)]
    exact low correction (active.keep keep) after ((keep.reg _ (by decide)).trans maxVal) spare

theorem listSpace : DropOne pc%L.list pc%L.listArgument := by drop_one L.list to L.listArgument

end Listing

theorem listCommand (correction : Correction) : Handle (.keyword .list) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, active, next⟩ := argument Listing.listSpace h cur enough
  change Sim _ (exec _ pc%L.list m)
  rw [Listing.parser start, run]
  exact Listing.arguments correction active next (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
