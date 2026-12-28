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

verify_pc 5700 .. 5736

private theorem capture (m : CPU.State) (gas : Nat) :
    exec (gas+2) 5732 m = segment gas 5736 (m.put .X30 5736) (some #[]) := by
  let a := m.put .X30 5736
  have act : atInstruction 12104 a = .ok (.edit, located (CPU.returnPC a .X30) a) := by
    rw [fetch 12104 (by decide)]; rfl
  rw [more (at5732 _)]
  change exec (gas+1) 12104 a = _
  unfold atInstruction at act
  rw [exec, segment, advance]
  unfold located at *
  rw [act, show CPU.returnPC a .X30 = 5736 by unfold a CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl]
  rfl

theorem foundEdit (render : Render) (h : Active s loc m)
    (split : s.work.lines = pre ++ l :: post)
    (idx : m.get .X10 = .ofNat 64 (start pre)) (num : m.get .X5 = .ofNat 64 l.number)
    (value : m.get .X7 = .ofNat 64 l.number) (enough : 490011 ≤ gas) :
    Sim (Spec.prefill s.work l) (exec gas 5724 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 11
  let a := ((m.put .X8 (m.get .X7)).put .X24 3).put .X30 5736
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
  rw [more (at5724 _), more (at5728 _), capture, internal (at5736 _)]
  change Sim _ (segment (k+6) 6044 a (some #[]))
  rw [internal (at6044 _), BitVec.shiftLeft_zero, internal (at6048 _), compared_ge,
    ite_eq_right (by simpa using within), internal (at6052 _), BitVec.shiftLeft_zero,
    internal (at6056 _), compared_ge, get_compared, get_compared, ite_eq_right (by simp [max]),
    internal (at6060 _), internal (at6064 _), compared_eq, get_compared, get_compared, flag,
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
    Sim (editResult s loc n) (exec gas 5712 m) := by
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+663312+1 := ⟨gas-663313, by omega⟩
  obtain ⟨g, t, left, run, fr, idx, num⟩ := search h small value 5716 k
  change exec (k+663312) 4720 (m.put .X30 5716) = exec g 5716 t at run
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
  rw [more (at5712 _), run, more (at5716 _), BitVec.shiftLeft_zero, more (at5720 _),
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
    Sim (Spec.editLine .terminal s loc ref) (exec gas 5704 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 13
  let a := m.put .X9 (m.get .X7)
  have active := h.current small .X7 value
  have val : a.get .X7 = .ofNat 64 (s.work.resolve ref) := by simp [a, get_put, value]
  obtain ⟨g, t, left, run, fr, zero⟩ := Display.startCall (s := a) 5712 k h.width active.column
  have step : exec (k+13) 5704 m = output (Display.margin s.column) (exec g 5712 t) :=
    (more (at5704 m)).trans ((more (at5708 a)).trans run)
  rw [step, editResult_eq]
  exact Match.start _ (searchEdit render (active.col fr (column := 0) (by decide) zero)
    small ((fr.reg _ (by decide)).trans val) (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow
