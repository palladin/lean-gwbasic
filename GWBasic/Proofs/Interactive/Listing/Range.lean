import GWBasic.Proofs.Interactive.Control.GoTo

/-! The sorted store lets LIST implement an inclusive range by a
single search followed by a walk up to the upper bound. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

def lower (w : Workspace) (ref : Option LineRef) := (ref.map w.resolve).getD 0
def upperBound (w : Workspace) (ref : Option LineRef) := (ref.map w.resolve).getD 65529

private theorem filter_upper {ls : List Line} (ordered : Store.Ordered ls) (last : Nat) :
    ls.filter (·.number ≤ last) = ls.takeWhile (·.number ≤ last) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.filter_cons, List.takeWhile_cons]
    split
    · rw [ih ordered.tail]
    · rename_i gt
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have := (List.pairwise_cons.mp ordered).1 a ha
      simp only [decide_eq_true_eq] at gt ⊢
      omega

theorem range_eq {w : Workspace} (ord : Store.Ordered w.lines) (r : LineRange) :
    w.range r = (after w.lines (lower w r.first)).takeWhile (·.number ≤ upperBound w r.last) := by
  let a := lower w r.first
  let b := upperBound w r.last
  let keep := fun l : Line => decide (a ≤ l.number) && decide (l.number ≤ b)
  have cut := Store.split_lines w.lines a
  have pre : (before w.lines a).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l mem
    have := Store.before_lt mem
    simp [keep, Nat.not_le.mpr this]
  have post : (after w.lines a).filter keep = (after w.lines a).filter (·.number ≤ b) := by
    apply List.filter_congr
    intro l mem
    simp [keep, Store.after_ge ord mem]
  have ordered := (List.pairwise_append.mp (show Store.Ordered (before w.lines a ++ after w.lines a)
    from cut.symm ▸ ord)).2.1
  change w.lines.filter keep = _
  conv => lhs; rw [← cut, List.filter_append, pre, post, List.nil_append, filter_upper ordered b]

verify_pc L.listStart .. L.listNext_20

theorem listNext {pre ls : List Line} (h : Active s loc m)
    (split : s.work.lines = pre ++ ls) (pos : m.get .X10 = .ofNat 64 (start pre))
    (num : m.get .X5 = .ofNat 64 (first ls)) (hi : last ≤ 65529)
    (top : m.get .X8 = .ofNat 64 last) (enough : 34 ≤ gas) :
    Sim (Spec.listLines .terminal s loc (ls.takeWhile (·.number ≤ last))) (exec gas pc%L.listNext m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 6
  obtain ⟨lim, fit, _⟩ := h.suffix split
  have bound : (m.get .X11 ≤ m.get .X10) ↔ (records ls).length = 0 := by
    rw [lim, pos, Store.ofNat_ge (by omega) (by omega)]
    omega
  let a := compared m .X10 (m.get .X11)
  have act := h.cmp .X10 (m.get .X11)
  rw [more (step%L.listNext _), BitVec.shiftLeft_zero, more (step%L.listNext_4 _), compared_ge]
  simp only [decide_eq_true_eq, bound]
  cases ls with
  | nil =>
    rw [ite_eq_left (show (records []).length = 0 from rfl)]
    exact prompt act (by omega)
  | cons l post =>
    have ne : (records (l :: post)).length ≠ 0 := by
      rw [show records (l :: post) = record l ++ records post from rfl, List.length_append, Store.record_length]
      omega
    have le := (h.recordAt split).1
    change m.get .X5 = .ofNat 64 l.number at num
    have upper : (a.get .X5 ≤ a.get .X8) ↔ l.number ≤ last := by
      rw [get_compared, get_compared, num, top, Store.ofNat_ge (by omega) (by omega)]
    have act' := act.cmp .X8 (a.get .X5)
    rw [ite_eq_right ne, more (step%L.listNext_8 _), BitVec.shiftLeft_zero, more (step%L.listNext_12 _),
      compared_ge, List.takeWhile_cons]
    have test : (!decide (a.get .X5 ≤ a.get .X8)) = true ↔ ¬ l.number ≤ last := by
      simp [upper]
    by_cases included : l.number ≤ last
    · rw [ite_eq_left (decide_eq_true included), ite_eq_right (mt test.mp (fun no => no included)),
        more (step%L.listNext_16 _), more (step%L.listNext_20 _), compared_eq, act'.direct]
      have normal : ¬ (mode loc == 3) = true := by cases loc <;> simp [mode] <;> decide
      rw [ite_eq_right normal]
      exact nextListing ⟨act'.cmp .X24 3, pre, l, post, last, split, included, hi, rfl, pos, num, top⟩ (by omega)
    · rw [ite_eq_right (mt of_decide_eq_true included), ite_eq_left (test.mpr included)]
      exact prompt act' (by omega)

theorem listStart {r : LineRange} (h : Active s loc m)
    (lo : lower s.work r.first ≤ 65529) (hi : upperBound s.work r.last ≤ 65529)
    (minVal : m.get .X7 = .ofNat 64 (lower s.work r.first))
    (maxVal : m.get .X8 = .ofNat 64 (upperBound s.work r.last)) (enough : 663347 ≤ gas) :
    Sim (Spec.listLines .terminal s loc (s.work.range r)) (exec gas pc%L.listStart m) := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+663312+1 := ⟨gas-663313, by omega⟩
  obtain ⟨g, t, left, run, fr, pos, val⟩ := search h lo minVal pc%L.listNext k
  change exec (k+663312) pc%L.findLine (m.put .X30 pc%L.listNext) = exec g pc%L.listNext t at run
  rw [more (step%L.listStart _), run, range_eq h.valid.order]
  exact listNext (h.keep fr) (Store.split_lines _ _).symm pos val hi
    ((fr.reg _ (by decide)).trans maxVal) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
