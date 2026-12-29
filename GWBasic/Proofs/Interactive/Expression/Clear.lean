import GWBasic.Proofs.Interactive.Expression.Single

/-! CLS in text mode. Modes 0 and 2 clear the screen and reset the
column. Mode 1 leaves the text untouched. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}

namespace Clear

verify_pc L.cls .. L.clearText_8
verify_pc L.device_clear

private theorem device (s : CPU.State) (gas : Nat) :
    exec (gas+1) pc%L.device_clear s = clear (exec gas (CPU.returnPC s .X30) s) := by
  have step := step%L.device_clear s
  unfold atInstruction at step
  rw [exec, segment, advance]
  unfold located at *
  rw [step]; rfl

theorem clearText (h : Status s p stop m) (cur : Cursor stop xs m)
    (source : Reach tail) (edge : Boundary xs tail) (lo : 66004 ≤ gas) :
    Sim (clear (Spec.advance .terminal {s with column := 0} {p with body := tail}))
      (exec gas pc%L.clearText m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 4
  let a := m.put .X30 pc%L.clearText_4
  have link : CPU.returnPC a .X30 = pc%L.clearText_4 := by simp [CPU.returnPC, a, get_put]; rfl
  rw [more (step%L.clearText _), device, link, more (step%L.clearText_4 _), more (step%L.clearText_8 _)]
  let b := a.put .X13 0
  have fr : Frame m b [.X30,.X13] := (Frame.refl.put (by decide)).put (by decide)
  have col : b.get .X13 = 0 := by simp [b, get_put]
  have status := h.col fr (by decide : 0 ≤ 80) col
  have next := afterStatement status.active status.place source (cur.keep fr) edge (by omega : 66000 ≤ j)
  exact Matches.request .clearScreen fun _ => next

private theorem mode {z : Int16} (h : Status s p stop m) (cur : Cursor stop xs m)
    (source : Reach tail) (edge : Boundary xs tail) (val : Holds m (.integer z))
    (conv : v.convert .integer = some (.integer z)) (lo : 66010 ≤ gas) :
    Sim (Spec.clearScreen .terminal s {p with body := tail} v) (exec gas pc%L.clsMode_12 m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 6
  rw [Spec.clearScreen, conv]
  dsimp only
  have sg : (m.get .X23 == 0) = true ↔ ¬z < 0 := by
    rw [val.1]
    by_cases neg : z < 0 <;> simp [signWord, Value.negative, neg]
  execute_pc L.clsMode_12 .. L.clsMode_16
  by_cases neg : z < 0
  · rw [ite_eq_left (by simp [neg]), ite_eq_left (by rw [compared_eq]; simpa using mt sg.mp (not_not_intro neg))]
    exact report (d := .illegal) (h.active.cmp _ _) (.inl (by decide)) (by omega)
  have no : ¬ (!(compared m .X23 0).equal) = true := by rw [compared_eq, sg.mpr neg]; decide
  rw [ite_eq_right no]
  have nonneg : 0 ≤ z.toInt := by simpa [Int16.lt_iff_toInt_lt] using neg
  have hi : 3 ≤ m.get .X17 ↔ z > 2 := by
    rw [BitVec.le_def, val.2.2, gt_iff_lt, Int16.lt_iff_toInt_lt]
    change 3 ≤ z.toInt.natAbs ↔ 2 < z.toInt
    omega
  execute_pc L.clsMode_20 .. L.clsMode_24
  by_cases large : z > 2
  · rw [ite_eq_left (by simp [large]), ite_eq_left (by rw [compared_ge, get_compared, decide_eq_true_eq, hi]; exact large)]
    exact report (d := .illegal) ((h.active.cmp _ _).cmp _ _) (.inl (by decide)) (by omega)
  have small : ¬ (compared (compared m .X23 0) .X17 3).ge = true := by
    rw [compared_ge, get_compared, decide_eq_true_eq, hi]; exact large
  rw [ite_eq_right (by simp [neg, large]), ite_eq_right small]
  execute_pc L.clsMode_28 .. L.clsMode_32
  let a := compared (compared (compared m .X23 0) .X17 3) .X17 1
  have fr : Frame m a [] := Frame.refl.cmp.cmp.cmp
  have one : a.equal = true ↔ (z == 1) = true := by
    change (a.get .X17 == 1) = true ↔ _
    rw [fr.reg _ (by decide), beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, val.2.2, ← Int16.toInt_inj]
    change z.toInt.natAbs = 1 ↔ z.toInt = 1
    omega
  by_cases same : (z == 1) = true
  · rw [ite_eq_left same, ite_eq_left (one.mpr same)]
    have status := h.keep fr
    exact afterStatement status.active status.place source (cur.keep fr) edge (by omega)
  · rw [ite_eq_right same, ite_eq_right (mt one.mp same)]
    exact clearText (h.keep fr) (cur.keep fr) source edge (by omega)

theorem clearScreen (h : Status s p stop m) (cur : Cursor stop xs m)
    (source : Reach tail) (edge : Boundary xs tail) (val : Holds m v)
    (lo : reserve p + 1000 ≤ gas) :
    Sim (Spec.clearScreen .terminal s {p with body := tail} v) (exec gas pc%L.clsMode m) := by
  have le := reserve_le p
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+364+1 := ⟨gas-365, by omega⟩
  have fr : Frame m (m.put .X8 2) [.X8] := Frame.refl.put (by decide)
  obtain ⟨g, t, fuel, step, ft, out⟩ := Conversion.cls.run (kind := .integer) (val.frame fr)
    (by rw [get_put, ite_eq_left rfl]; rfl) j
  have ctx := (h.keep fr).keep ft
  rw [more (step%L.clsMode _), step]
  unfold Value.coerceTo at out ⊢
  cases eq : v.convert .integer with
  | none =>
    rw [Spec.clearScreen, eq]
    exact diagnostic (p := p) .overflow ctx (by omega)
  | some z =>
    have kind := converted_kind eq
    cases z with
    | single | double => cases kind
    | integer z =>
      rw [eq] at out
      rcases out with err | ok
      · cases err
      cases ok with
      | ordinary held _ => exact mode ctx ((cur.keep fr).keep ft) source edge held eq (by omega)

theorem space : DropOne pc%L.cls pc%L.clsArgument := by drop_one L.cls to L.clsArgument

private theorem empty : Test.Chain .X1 pc%L.clsArgument_24 pc%L.clsArgument (boundaryTests pc%L.clearText) := by
  test_chain L.clsArgument to L.clsArgument_24

private theorem endTest : EndTest pc%L.clsArgument_28 pc%L.clsMode := by
  constructor
  intro xs m stop gas cur
  have test : Test.Chain .X1 pc%L.clsArgument_52 pc%L.clsArgument_28 (boundaryTests pc%L.clsMode) := by
    test_chain L.clsArgument_28 to L.clsArgument_52
  obtain ⟨g, t, lo, run, fr, _⟩ := cur.testEnd test (by omega : gas+1+6 ≤ gas+7)
  by_cases eq : (splitArgs xs).1 = []
  · rw [ite_eq_left eq] at run ⊢
    exact ⟨g, t, by omega, run, fr⟩
  · rw [ite_eq_right eq] at run ⊢
    obtain ⟨j, rfl⟩ := splitGas g 1
    rw [more (step%L.clsArgument_52 _)] at run
    exact ⟨j, t, by omega, run, fr⟩

private def action (s : Spec.State) (p : Spec.Cursor) (tail : Code) : Action :=
  fun col v => Spec.clearScreen .terminal {s with column := col} {p with body := tail} v

private theorem spec (s : Spec.State) (p : Spec.Cursor) (tail : Code) (ne : xs ≠ []) :
    respond s p tail (Spec.Parser.command .cls xs) = whole s p xs (action s p tail) := by
  rw [whole_spec, Spec.Parser.command, ite_eq_right (by simpa using ne)]
  cases Spec.Parser.singleExpression xs <;> rfl

theorem correct (ops : Operators) : Handle (.keyword .cls) := by
  intro s p stop gas m xs h start _ cur lo
  obtain ⟨g, a, fuel, step, ha, after⟩ := argument space h cur lo
  have shape := h.tokens start
  have bound := enough p
  unfold capacity at bound
  obtain ⟨u, t, spare, branch, fr, next⟩ := after.testEnd empty
    (by omega : reserve p + 790001 + 6 ≤ g)
  change Sim _ (exec _ pc%L.cls m)
  rw [perform start (by decide), step, branch]
  by_cases eq : (splitArgs (spaces xs)).1 = []
  · rw [ite_eq_left eq, eq]
    have edge := split_boundary_part eq
    exact clearText (ha.keep fr) next (reachAfter shape.tail.spaces edge) edge
      (by have := reserve_le p; omega)
  rw [ite_eq_right eq, spec _ _ _ eq]
  obtain ⟨j, rfl⟩ := splitGas u 1
  rw [more (step%L.clsArgument_24 _)]
  apply singleCall ops (ha.keep fr) next shape.tail.spaces (spaces_twice _) endTest (by omega)
  intro col g ys v t status cursor source edge held _ left
  exact clearScreen status cursor source edge held left

end Clear

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
