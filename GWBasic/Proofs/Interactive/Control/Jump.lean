import GWBasic.Proofs.Interactive.Control.End

/-! A self-jump reuses the loaded record. Strict line ordering proves
that a full search would select that exact record. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Store (records start before after first)

verify_pc L.seekLine .. L.seekTarget_16

abbrev seekRegs : List XReg := [.X10, .X5, .X20, .X27, .X30]

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas n stop : Nat}
  {pre post : List Spec.Line} {l : Spec.Line} {p : Spec.Cursor}

theorem search (h : Active s loc m) (small : n ≤ 65529) (value : m.get .X7 = .ofNat 64 n)
    (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+663312) pc%L.findLine (m.put .X30 pc.toUInt64.toBitVec) =
        exec g pc t ∧ Frame m t seekRegs ∧
      t.get .X10 = .ofNat 64 (start (before s.work.lines n)) ∧
      t.get .X5 = .ofNat 64 (first (after s.work.lines n)) := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have fr : Frame m a [.X30] := Frame.refl.put (by decide)
  have active := h.keep fr
  have fits := h.stored.capacity
  rw [← program_size] at fits
  have le : (records (before s.work.lines n)).length ≤ 60300 := by
    rw [← Store.split_lines s.work.lines n, List.flatMap_append, List.length_append] at fits
    unfold records
    omega
  obtain ⟨g, t, lo, run, keep, pos, num⟩ := Store.findLine (gas+663312) gas h.valid.toListing
    (by omega : n ≤ 65535) (by omega) fits active.limit ((fr.reg _ (by decide)).trans value)
    active.stored.listing
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]] at run
  exact ⟨g, t, lo, run, (fr.weaken (by decide)).trans (keep.weaken (by decide)), pos, num⟩

theorem self_target {w : Spec.Workspace} (ord : Store.Ordered w.lines) (split : w.lines = pre ++ l :: post) :
    w.target l.number = some (l :: post) := by
  rw [split] at ord
  have lower := (List.pairwise_append.mp ord).2.2
  have found : (pre ++ l :: post).dropWhile (·.number < l.number) = l :: post := by
    clear split ord
    induction pre with
    | nil => simp
    | cons hd pre ih =>
      have lt := lower hd (by simp) l (by simp)
      rw [List.cons_append, List.dropWhile_cons, ite_eq_left (by simpa using lt)]
      exact ih (fun a ha => lower a (by simp [ha]))
  rw [Spec.Workspace.target, split, found]
  simp

private theorem target (h : Active s p.line m) (small : n ≤ 65529)
    (value : m.get .X17 = .ofNat 64 n) (enough : 677096 ≤ gas) :
    Sim (Spec.jump .terminal s p n) (exec gas pc%L.seekTarget m) := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+663312+2 := ⟨gas-663314, by omega⟩
  let a := m.put .X7 (m.get .X17)
  have fr : Frame m a [.X7] := Frame.refl.put (by decide)
  have num : a.get .X7 = .ofNat 64 n := by simp [a, get_put, value]
  obtain ⟨g, t, lo, run, saved, pos, val⟩ := search (h.keep fr) small num pc%L.seekTarget_8 k
  obtain ⟨u, rfl⟩ := splitGas g 3
  let b := compared t .X7 (t.get .X5)
  have active := ((h.keep fr).keep saved).cmp .X7 (t.get .X5)
  have split := (Store.split_lines s.work.lines n).symm
  have test : b.equal = true ↔ n = first (after s.work.lines n) := by
    have le : first (after s.work.lines n) ≤ 65535 := by
      have valid := h.valid.toListing.sub (show after s.work.lines n ⊆ s.work.lines from List.dropWhile_subset _)
      cases eq : after s.work.lines n with
      | nil => exact Nat.le_refl _
      | cons hd tl =>
        rw [eq] at valid
        exact Nat.le_trans (valid.number hd (by simp)) (by decide)
    change (t.get .X7 == t.get .X5) = true ↔ _
    rw [beq_iff_eq, saved.reg _ (by decide), num, val, Store.ofNat_eq (by omega) (by omega)]
  have step : exec (k+663312+2) pc%L.seekTarget m =
      exec (u+1) (if !b.equal then pc%L.undefinedLine else pc%L.seekTarget_16) b := by
    refine (more (step%L.seekTarget _)).trans ((more (step%L.seekTarget_4 a)).trans (run.trans ?_))
    rw [more (step%L.seekTarget_8 _), BitVec.shiftLeft_zero, more (step%L.seekTarget_12 _)]
  rw [step, Spec.jump, Spec.Workspace.target]
  generalize eq : s.work.lines.dropWhile (·.number < n) = ls
  unfold after at split test val
  rw [eq] at split test val
  cases ls with
  | nil =>
    have ne : ¬ n = first [] := by change n ≠ 65535; omega
    rw [ite_eq_left (by simp [← Bool.not_eq_true, test, ne])]
    exact report (d := .undefinedLine) active (.inl (by decide)) (by omega)
  | cons hd tl =>
    change b.equal = true ↔ n = hd.number at test
    change Sim (match if hd.number == n then some (hd :: tl) else none with
      | none => Spec.report .terminal s p.line .undefinedLine
      | some lines => Spec.beginLine .terminal s lines) _
    by_cases hit : n = hd.number
    · rw [ite_eq_left (beq_iff_eq.mpr hit.symm), ite_eq_right (by simp [test.mpr hit]), more (step%L.seekTarget_16 _)]
      exact enterRecord active split pos val (by omega)
    · rw [ite_eq_right (by simp [Ne.symm hit]), ite_eq_left (by simp [← Bool.not_eq_true, test, hit])]
      exact report (d := .undefinedLine) active (.inl (by decide)) (by omega)

theorem jump (h : Active s p.line m) (place : Place s.work m stop p.line p.following)
    (small : n ≤ 65529) (value : m.get .X17 = .ofNat 64 n) (enough : 677100 ≤ gas) :
    Sim (Spec.jump .terminal s p n) (exec gas pc%L.seekLine m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  let a := compared m .X24 1
  have act := h.cmp .X24 1
  rw [more (step%L.seekLine _), more (step%L.seekLine_4 _), compared_eq, h.direct]
  cases p with
  | mk origin code following =>
    dsimp only at h act place ⊢
    cases place with
    | direct _ =>
      rw [ite_eq_left (by decide)]
      exact target act small value (by omega)
    | @stored pre l post split pos endPtr =>
      obtain ⟨bound, line⟩ := h.location l.number rfl
      have test : (compared a .X17 (a.get .X12)).equal = true ↔ n = l.number := by
        rw [compared_eq, get_compared, get_compared, value, line, beq_iff_eq, Store.ofNat_eq (by omega) (by omega)]
      rw [ite_eq_right (by change ¬(!(1#64 == 1)) = true; decide),
        more (step%L.seekLine_8 _), BitVec.shiftLeft_zero, more (step%L.seekLine_12 _)]
      have active := act.cmp .X17 (a.get .X12)
      by_cases self : n = l.number
      · rw [ite_eq_left (test.mpr self), self, Spec.jump, self_target h.valid.order split]
        exact restartLine active split pos (by omega)
      · rw [ite_eq_right (mt test.mp self)]
        exact target active small value (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
