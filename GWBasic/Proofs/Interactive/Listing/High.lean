import GWBasic.Proofs.Interactive.Listing.Grammar

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

theorem Cursor.testEnd {pc yes no : Int64} {reserve : Nat}
    (cur : Cursor stop xs m) (test : Test.Chain .X1 no pc (boundaryTests yes))
    (enough : reserve + 6 ≤ gas) :
    ∃ g t, reserve ≤ g ∧ exec gas pc m = exec g (if (splitArgs xs).1 = [] then yes else no) t ∧
      Frame m t [] ∧ Cursor stop xs t := by
  obtain ⟨k, rfl⟩ := splitGas gas 6
  obtain ⟨u, t, lo, run, fr, out⟩ := cur.tests test k
  rw [boundary_select cur.ok] at run
  exact ⟨u, t, by omega, run, fr, out⟩

namespace Listing

verify_pc L.listRange .. L.rangeArgument_20
verify_pc L.rangeLast .. L.listBegin_24

theorem highCheck : Test.Chain .X1 pc%L.rangeArgument_24 pc%L.rangeArgument (boundaryTests pc%L.listBegin) := by
  test_chain L.rangeArgument to L.rangeArgument_24

theorem endCheck : Test.Chain .X1 pc%L.listBegin_24 pc%L.listBegin (boundaryTests pc%L.listStart) := by
  test_chain L.listBegin to L.listBegin_24

theorem beginList {r : LineRange} (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m)
    (lo : lower s.work r.first ≤ 65529) (hi : upperBound s.work r.last ≤ 65529)
    (minVal : m.get .X7 = .ofNat 64 (lower s.work r.first))
    (maxVal : m.get .X8 = .ofNat 64 (upperBound s.work r.last)) (enough : 1160007 ≤ gas) :
    Sim (respond s p.line (finish r (splitArgs xs).1)) (exec gas pc%L.listBegin m) := by
  obtain ⟨g, t, left, run, fr, _⟩ := cur.testEnd endCheck (by omega : 1160001 + 6 ≤ gas)
  rw [run, finish]
  split
  · exact listStart (h.active.keep fr) lo hi
      ((fr.reg _ (by decide)).trans minVal) ((fr.reg _ (by decide)).trans maxVal) (by omega)
  · obtain ⟨k, rfl⟩ := splitGas g 1
    rw [more (step%L.listBegin_24 _)]
    exact correction (h.keep fr) (by omega)

theorem high {a : Option LineRef} (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m) (lo : lower s.work a ≤ 65529)
    (minVal : m.get .X7 = .ofNat 64 (lower s.work a)) (maxVal : m.get .X8 = 65529)
    (enough : 1190000 ≤ gas) :
    Sim (respond s p.line (readHigh a (splitArgs xs).1)) (exec gas pc%L.rangeArgument m) := by
  obtain ⟨g, t, left, run, fr, next⟩ := cur.testEnd highCheck (by omega : 1189994 + 6 ≤ gas)
  rw [run, readHigh]
  have low := (fr.reg _ (by decide : XReg.X7 ∉ [])).trans minVal
  by_cases empty : (splitArgs xs).1 = []
  · rw [ite_eq_left empty, ite_eq_left empty]
    have step := beginList (r := ⟨a, none⟩) correction (h.keep fr) next lo
      (by exact Nat.le_refl _) low ((fr.reg _ (by decide)).trans maxVal) (by omega : 1160007 ≤ g)
    rw [finish, ite_eq_left empty] at step
    exact step
  rw [ite_eq_right empty, ite_eq_right empty]
  obtain ⟨u, b, spare, active, saved, invalid | ⟨ref, y, spec, small, val, after, call⟩⟩ :=
    lastRef.run (h.keep fr) next (by omega : 1160008 + 29847 ≤ g)
  · rw [invalid.1, invalid.2]
    exact correction active (by omega)
  · obtain ⟨v, rfl⟩ := splitGas u 1
    let c := b.put .X8 (b.get .X17)
    have init : Frame b c [.X8] := Frame.refl.put (by decide)
    have min := (init.reg .X7 (by decide)).trans ((saved _ (by decide)).trans low)
    have max : c.get .X8 = .ofNat 64 (s.work.resolve ref) := by simp [c, get_put, val]
    rw [spec, call, more (step%L.rangeLast _)]
    exact beginList (r := ⟨a, some ref⟩) correction (active.keep init) (after.keep init)
      lo small min max (by omega)

theorem range {a : Option LineRef} (correction : Correction) (h : Status s p stop m)
    (cur : Cursor stop xs m) (sep : head xs = 45)
    (lo : lower s.work a ≤ 65529) (minVal : m.get .X7 = .ofNat 64 (lower s.work a))
    (maxVal : m.get .X8 = 65529) (enough : 1203800 ≤ gas) :
    Sim (respond s p.line (readTail a (splitArgs xs).1)) (exec gas pc%L.listRange m) := by
  have drop : DropOne pc%L.listRange pc%L.rangeArgument := by drop_one L.listRange to L.rangeArgument
  obtain ⟨ys, eq⟩ : begins (.char '-') xs := (head_char cur.ok (by decide) (by decide)).mp sep
  subst xs
  obtain ⟨g, t, left, run, fr, next⟩ := dropChar drop cur (by omega : 1190000 + 13775 ≤ gas)
  rw [split_cons _ (by decide) (by decide) (by decide), run]
  have step := high correction (h.keep fr) next lo ((fr.reg _ (by decide)).trans minVal)
    ((fr.reg _ (by decide)).trans maxVal) left
  rw [split_spaces] at step
  exact step

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
