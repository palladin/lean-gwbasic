import GWBasic.Proofs.Interactive.Listing.Row

/-! EDIT starts capture only once the search has found the exact
record. An unsuccessful edit still updates the current line number. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {pre post : List Line} {l : Line}

verify_pc L.editTarget .. L.editLine_32

private theorem capture (m : CPU.State) (gas : Nat) :
    exec (gas+2) pc%L.editLine_28 m = segment gas pc%L.editLine_32 (m.put .X30 pc%L.editLine_32) (some #[]) := by
  let a := m.put .X30 pc%L.editLine_32
  have act : atInstruction pc%L.device_edit a = .ok (.edit, located (CPU.returnPC a .X30) a) := by
    rw [fetch pc%L.device_edit (by decide)]; rfl
  rw [more (step%L.editLine_28 _)]
  change exec (gas+1) pc%L.device_edit a = _
  unfold atInstruction at act
  rw [exec, segment, advance]
  unfold located at *
  rw [act, show CPU.returnPC a .X30 = pc%L.editLine_32 by unfold a CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl]
  rfl

theorem foundEdit (render : Render) (h : Active s loc m)
    (split : s.work.lines = pre ++ l :: post)
    (idx : m.get .X10 = .ofNat 64 (start pre)) (num : m.get .X5 = .ofNat 64 l.number)
    (value : m.get .X7 = .ofNat 64 l.number) (enough : 490011 ≤ gas) :
    Sim (Spec.prefill s.work l) (exec gas pc%L.editLine_20 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 11
  let a := ((m.put .X8 (m.get .X7)).put .X24 3).put .X30 pc%L.editLine_32
  have init : Frame m a [.X8, .X24, .X30] := by unfold a; keep_registers
  have ⟨lim, fit, _⟩ := h.suffix split
  have within : ¬ a.get .X11 ≤ a.get .X10 := by
    rw [init.reg _ (by decide), init.reg _ (by decide), lim, idx, Store.ofNat_ge (by omega) (by omega)]
    rw [show records (l :: post) = record l ++ records post from rfl, List.length_append, Store.record_length]
    omega
  have max : a.get .X5 ≤ a.get .X8 := by
    simp [a, get_put, value, num]
  let b := compared (compared a .X10 (a.get .X11)) .X8 (a.get .X5)
  let t := compared b .X24 3
  have flag : a.get .X24 = 3 := by simp [a, get_put]
  have keep : Frame m t [.X8, .X24, .X30] := init.cmp.cmp.cmp
  have saved := (keep.reg .X11 (by decide)).trans h.limit
  have mem := transfer h.stored keep.mem (keep.reg _ (by decide)) (by rw [← program_size]; exact saved)
  rw [more (step%L.editLine_20 _), more (step%L.editLine_24 _), capture, internal (step%L.editLine_32 _)]
  change Sim _ (segment (k+6) pc%L.listNext a (some #[]))
  rw [internal (step%L.listNext _), BitVec.shiftLeft_zero, internal (step%L.listNext_4 _), compared_ge,
    ite_eq_right (by simpa using within), internal (step%L.listNext_8 _), BitVec.shiftLeft_zero,
    internal (step%L.listNext_12 _), compared_ge, get_compared, get_compared, ite_eq_right (by simp [max]),
    internal (step%L.listNext_16 _), internal (step%L.listNext_20 _), compared_eq, get_compared, get_compared, flag,
    ite_eq_left (by decide)]
  exact editRow render h.valid mem split ((keep.reg _ (by decide)).trans idx)
    ((keep.reg _ (by decide)).trans num) saved flag (by omega)

def editResult (s : Spec.State) (loc : Option Nat) (n : Nat) : Spec.Response :=
  match (s.work.target n).bind List.head? with
  | none => Spec.report .terminal s loc .undefinedLine
  | some l => Spec.prefill s.work l

theorem editResult_eq (s : Spec.State) (loc : Option Nat) (ref : LineRef) :
    Spec.editLine .terminal s loc ref =
      Spec.startLine s.column (editResult {s with column := 0, work.current := s.work.resolve ref}
        loc (s.work.resolve ref)) := by
  unfold Spec.editLine editResult
  dsimp only
  cases (Workspace.target {s.work with current := s.work.resolve ref} (s.work.resolve ref)).bind List.head?
  · rw [report_spec _ _ _ (.inl (by decide)), report_spec _ _ _ (.inl (by decide))]
    rfl
  · rfl

private theorem searchEdit (render : Render) (h : Active s loc m)
    (small : n ≤ 65529) (value : m.get .X7 = .ofNat 64 n) (enough : 1153326 ≤ gas) :
    Sim (editResult s loc n) (exec gas pc%L.editLine_8 m) := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+663312+1 := ⟨gas-663313, by omega⟩
  obtain ⟨g, t, left, run, fr, idx, num⟩ := search h small value pc%L.editLine_12 k
  change exec (k+663312) pc%L.findLine (m.put .X30 pc%L.editLine_12) = exec g pc%L.editLine_12 t at run
  obtain ⟨u, rfl⟩ := splitGas g 2
  have val := (fr.reg .X7 (by decide)).trans value
  have act := (h.keep fr).cmp .X7 (t.get .X5)
  have cut := (Store.split_lines s.work.lines n).symm
  have test : (t.get .X7 == t.get .X5) = true ↔ n = first (after s.work.lines n) := by
    have le : first (after s.work.lines n) ≤ 65535 := by
      have valid := h.valid.toListing.sub (show after s.work.lines n ⊆ s.work.lines from List.dropWhile_subset _)
      cases eq : after s.work.lines n with
      | nil => exact Nat.le_refl _
      | cons hd tl =>
        rw [eq] at valid
        exact Nat.le_trans (valid.number hd (by simp)) (by decide)
    rw [beq_iff_eq, val, num, Store.ofNat_eq (by omega) (by omega)]
  rw [more (step%L.editLine_8 _), run, more (step%L.editLine_12 _), BitVec.shiftLeft_zero, more (step%L.editLine_16 _),
    compared_eq, editResult, Workspace.target]
  generalize eq : s.work.lines.dropWhile (·.number < n) = ls
  unfold after at cut num test
  rw [eq] at cut num test
  cases ls with
  | nil =>
    have ne : n ≠ first [] := by change n ≠ 65535; omega
    rw [ite_eq_left (by simp [← Bool.not_eq_true, test, ne])]
    exact report (d := .undefinedLine) act (.inl (by decide)) (by omega)
  | cons l post =>
    change (t.get .X7 == t.get .X5) = true ↔ n = l.number at test
    dsimp only
    by_cases hit : n = l.number
    · rw [ite_eq_left (beq_iff_eq.mpr hit.symm), ite_eq_right (by simp [test.mpr hit])]
      rw [hit] at val
      exact foundEdit render act cut idx num val (by omega)
    · rw [ite_eq_right (by simp [Ne.symm hit]), ite_eq_left (by simp [← Bool.not_eq_true, test, hit])]
      exact report (d := .undefinedLine) act (.inl (by decide)) (by omega)

theorem editLine {ref : LineRef} (render : Render) (h : Active s loc m)
    (small : s.work.resolve ref ≤ 65529) (value : m.get .X7 = .ofNat 64 (s.work.resolve ref))
    (enough : 1153339 ≤ gas) :
    Sim (Spec.editLine .terminal s loc ref) (exec gas pc%L.editLine m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 13
  let a := m.put .X9 (m.get .X7)
  have active := h.current small .X7 value
  have val : a.get .X7 = .ofNat 64 (s.work.resolve ref) := by simp [a, get_put, value]
  obtain ⟨g, t, left, run, fr, zero⟩ := Display.startCall (s := a) pc%L.editLine_8 k h.width active.column
  have step : exec (k+13) pc%L.editLine m = output (Display.margin s.column) (exec g pc%L.editLine_8 t) :=
    (more (step%L.editLine m)).trans ((more (step%L.editLine_4 a)).trans run)
  rw [step, editResult_eq]
  exact Match.start _ (searchEdit render (active.col fr (column := 0) (by decide) zero)
    small ((fr.reg _ (by decide)).trans val) (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow
