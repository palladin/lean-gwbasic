import GWBasic.Proofs.Interactive.Assignment.Memory

/-! The address saved in X2 determines the conversion type. A fatal
error exits without writing. A recoverable overflow emits its warning
and stores the saturated value at the original address. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Assignment

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Expression (reserve diagnostic reserve_le)
open Spec.Parser (assignment variableName)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {i : Fin 26} {kind : NumericType} {c : Char}

verify_pc L.storeValue .. L.storeValue_24
verify_pc L.storePacked .. L.storePacked_8

private theorem select (dest : m.get .X2 = .ofNat 64 (slot i kind)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.storeValue m = exec g pc%L.assignConvert t ∧
      Frame m t [.X8] ∧ t.get .X8 = width kind := by
  have int : ¬564 ≤ m.get .X2 ↔ kind = .integer := by
    rw [dest, BitVec.le_def, BitVec.toNat_ofNat]
    change ¬564 ≤ slot i kind % 2^64 ↔ _
    cases kind <;> simp [slot] <;> omega
  have double : 668 ≤ m.get .X2 ↔ kind = .double := by
    rw [dest, BitVec.le_def, BitVec.toNat_ofNat]
    change 668 ≤ slot i kind % 2^64 ↔ _
    cases kind <;> simp [slot] <;> omega
  execute_pc L.storeValue .. L.storeValue_8
  have test : (!(compared (m.put .X8 2) .X2 564).ge) = true ↔ kind = .integer := by
    rw [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, get_put, ite_eq_right (by decide), int]
  by_cases eq : kind = .integer
  · rw [ite_eq_left (test.mpr eq), eq]
    exact ⟨_, _, by omega, rfl, (Frame.refl.put (by decide)).cmp, by simp [get_put, get_compared]; rfl⟩
  rw [ite_eq_right (mt test.mp eq)]
  execute_pc L.storeValue_12 .. L.storeValue_20
  simp only [compared_ge, get_compared, get_put, ite_false, reduceCtorEq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  cases kind with
  | integer => contradiction
  | single =>
    rw [ite_eq_left (mt double.mp (by decide))]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared]; rfl
  | double =>
    rw [ite_eq_right (not_not_intro (double.mpr rfl)), more (step%L.storeValue_24 _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · simp [get_put]; rfl

variable {input : Value} {after : Values}

private theorem store (h : Status s p stop m) (cur : Cursor stop xs m)
    (source : Reach tail) (edge : Boundary xs tail) (val : Holds m v)
    (dest : m.get .X2 = .ofNat 64 (slot i kind))
    (assigned : outcome (Spec.assign s.work.vars (name i kind) input) = some after)
    (converted : outcome (input.coerceTo kind) = some v) (lo : 66083 ≤ gas) :
    Sim (Spec.advance .terminal {s with work.vars := after} {p with body := tail})
      (exec gas pc%L.storePacked m) := by
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+80+2 := ⟨gas-83, by omega⟩
  let a := (m.put .X19 (m.get .X2)).put .X30 pc%L.storePacked_8
  have link : Frame m a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have pos : a.get .X19 = .ofNat 64 (slot i kind) := by simp [a, get_put, dest]
  have fit : slot i kind + bytes v.kind ≤ 65536 := by
    rw [coerced_kind converted]; have := slotBound i kind; omega
  obtain ⟨g, t, fuel, wr, run⟩ := writeValue (val.frame link) pos fit (j+1)
  have write : Write m t i kind v := (wr.weaken (by decide)).before (link.weaken (by decide))
  obtain ⟨status, next⟩ := preserve h cur assigned converted write
  obtain ⟨u, rfl⟩ := splitGas g 1
  rw [show CPU.returnPC a .X30 = pc%L.storePacked_8 by simp [CPU.returnPC, a, get_put]; rfl] at run
  execute_pc L.storePacked .. L.storePacked_4
  rw [run, more (step%L.storePacked_8 _)]
  exact afterStatement status.active status.place source next edge (by omega)

def action (s : Spec.State) (p : Spec.Cursor) (tail : Code) (x : Spec.Variable) : Expression.Action :=
  fun col v => (Spec.assign s.work.vars x v).deliver col fun column result =>
    match result with
    | .error d => Spec.report .terminal {s with column} p.line d
    | .ok vars => Spec.advance .terminal {s with column, work.vars := vars} {p with body := tail}

theorem assignValue (h : Status s p stop m) (cur : Cursor stop xs m)
    (source : Reach tail) (edge : Boundary xs tail) (val : Holds m v)
    (dest : m.get .X2 = .ofNat 64 (slot i kind)) (lo : reserve p + 1000 ≤ gas) :
    Sim (action s p tail (name i kind) s.column v) (exec gas pc%L.storeValue m) := by
  have le := reserve_le p
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+403+7 := ⟨gas-410, by omega⟩
  obtain ⟨g, a, fuel, step, fr, code⟩ := select dest (j+403)
  obtain ⟨l, rfl⟩ := splitGas g 403
  obtain ⟨u, t, low, result⟩ := Conversion.storeSite.run (val.frame fr) code l
  have ctx := h.keep fr
  have next := cur.keep fr
  have pos := (fr.reg .X2 (by decide)).trans dest
  rw [step, action, Spec.assign, show (name i kind).kind = kind from rfl]
  generalize eq : v.coerceTo kind = r at result ⊢
  cases result with
  | ok ft out run =>
    rw [run]
    exact store (input := v) (ctx.keep ft) (next.keep ft) source edge out
      ((ft.reg _ (by decide)).trans pos)
      (by rw [Spec.assign, show (name i kind).kind = kind from rfl, eq]; rfl)
      (by rw [eq]; rfl) (by omega)
  | error ft run =>
    rw [run]
    exact diagnostic (p := p) .overflow (ctx.keep ft) (by omega)
  | warning ft col out run =>
    rw [run]
    have after : Status {s with column := 0} p stop t :=
      ctx.col ft (by decide) col
    apply Match.output
    exact store (input := v) after (next.keep ft) source edge out
      ((ft.reg _ (by decide)).trans pos)
      (by rw [Spec.assign, show (name i kind).kind = kind from rfl, eq]; rfl)
      (by rw [eq]; rfl) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Assignment
