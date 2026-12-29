import GWBasic.Proofs.Interactive.Assignment.Store

/-! The two assignment spellings meet at scalar. The left-hand side is
resolved before the right-hand expression is read. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Assignment

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Expression (reserve diagnostic reserve_le)
open Spec.Parser (assignment variableName)
open Packed

open Expression (EndTest nextCall singleCall whole whole_spec deliver)
open Expression.Scalar (letter Spelling)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {i : Fin 26} {kind : NumericType} {c : Char}

verify_pc L.let .. L.assign_44

private def tests : List Test.Case := [⟨.eq,0,pc%L.storeValue⟩,⟨.eq,39,pc%L.storeValue⟩,⟨.ne,58,pc%L.syntax⟩]

private theorem endTest : EndTest pc%L.assign_24 pc%L.storeValue := by
  constructor
  intro xs m stop gas cur
  have test : Test.Chain .X1 pc%L.storeValue pc%L.assign_24 tests := by
    test_chain L.assign_24 to L.storeValue
  obtain ⟨g, t, lo, run, fr, _⟩ := cur.tests test (gas+1)
  have eq : ∀ b : UInt8, Test.select pc%L.storeValue (CPU.widen b) tests =
      if b = 0 ∨ b = 39 ∨ b = 58 then pc%L.storeValue else pc%L.syntax := by decide +kernel
  rw [eq] at run
  simp only [split_empty cur.ok]
  exact ⟨g, t, by omega, run, fr⟩

private def rhs (name : Spec.Variable) (xs : Code) : Except Diagnostic Spec.Statement := do
  let .char '=' :: more := xs | throw .syntaxError
  return .assign name (← Spec.Parser.singleExpression more)

private theorem rhs_spec (s : Spec.State) (p : Spec.Cursor) (x : Spec.Variable) (tail xs : Code) :
    respond s p tail (rhs x (.char '=' :: xs)) = whole s p (spaces xs) (action s p tail x) := by
  rw [show whole s p (spaces xs) (action s p tail x) = whole s p xs (action s p tail x) by
    rw [whole, Expression.full_spaces]; rfl, whole_spec]
  rw [rhs]
  cases Spec.Parser.singleExpression xs with
  | error => rfl
  | ok e =>
    change Spec.executeStatement _ _ _ (.assign x e) = _
    dsimp only [deliver, Spec.evaluate]
    rw [Spec.executeStatement, Spec.evaluate, Expression.deliver_bind]
    congr 1

theorem right (ops : Expression.Operators) (h : Status s p stop m) (cur : Cursor stop xs m)
    (shape : Reach xs) (dest : m.get .X19 = .ofNat 64 (slot i kind))
    (lo : reserve p + 804000 ≤ gas) :
    Sim (respond s p (splitArgs xs).2 (rhs (name i kind) (splitArgs xs).1)) (exec gas pc%L.assign_4 m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 3
  let a := compared (m.put .X2 (m.get .X19)) .X1 61
  have fr : Frame m a [.X2] := (Frame.refl.put (by decide)).cmp
  have pos : a.get .X2 = .ofNat 64 (slot i kind) := by simp [a, get_compared, get_put, dest]
  have test : (!a.equal) = true ↔ head xs ≠ 61 := by
    simp only [a, compared_eq, get_put, reduceCtorEq, ite_false, cur.val, Bool.not_eq_true',
      beq_eq_false_iff_ne]
    exact not_congr (Scan.byte_eq (v := 61))
  execute_pc L.assign_4 .. L.assign_12
  by_cases eq : head xs = 61
  case neg =>
    have ne : ¬begins (.char '=') (splitArgs xs).1 :=
      mt (split_begins (b := 61) cur.ok (by decide) (by decide) (by decide) (by decide)).mpr eq
    rw [ite_eq_left (test.mpr eq), rhs]
    · exact diagnostic .syntaxError (h.keep fr) (by omega)
    · exact fun ys e => ne ⟨ys,e⟩
  rw [ite_eq_right (mt test.mp (not_not_intro eq))]
  obtain ⟨ys, e⟩ : ∃ ys, xs = .char '=' :: ys :=
    (head_char (b := 61) cur.ok (by decide) (by decide)).mp eq
  subst xs
  have len := Nat.le_trans (size_le (List.suffix_cons _ _)) cur.bound
  have used : leading (packed ys) ≤ size ys := leading_le _
  obtain ⟨u, rfl⟩ : ∃ u, j = u+1+5+leading (packed ys)*5+2 :=
    ⟨j-(8+leading (packed ys)*5), by omega⟩
  have after := cur.keep fr
  obtain ⟨t, read, ft, next⟩ := nextCall after.toBuffer after.ptr rfl pc%L.assign_20 (u+1)
  change exec (u+1+5+leading (packed ys)*5+1) pc%L.nextChar (a.put .X30 pc%L.assign_20) = _ at read
  rw [more (step%L.assign_16 _), read, more (step%L.assign_20 _), split_cons _ (by decide) (by decide) (by decide)]
  dsimp only
  rw [rhs_spec, ← show (splitArgs (spaces ys)).1 = spaces (splitArgs ys).1 by rw [split_spaces],
    ← show (splitArgs (spaces ys)).2 = (splitArgs ys).2 by rw [split_spaces]]
  apply singleCall ops ((h.keep fr).keep ft) next shape.tail.spaces (spaces_twice _) endTest (by omega)
  intro col g rest v b status cursor source edge held saved fuel
  exact assignValue status cursor source edge held (saved.trans ((ft.reg _ (by decide)).trans pos)) fuel

private theorem parsedName (spelling : Spelling c xs ys kind)
    (alpha : c.isAlpha = true) (range : 65 ≤ c.toNat ∧ c.toNat < 91) :
    assignment (splitArgs (.char c :: xs)).1 = rhs ⟨c,kind⟩ (splitArgs ys).1 := by
  have no := Expression.Scalar.plain range
  rw [split_cons _ (by simp [no.1]) (by simp [no.2.1]) (by simp [no.2.2.1])]
  simp [assignment, alpha, spelling.parse, rhs]
  split <;> split <;> grind

theorem left (ops : Expression.Operators) (h : Status s p stop m) (cur : Cursor stop (.char c :: xs) m)
    (shape : Reach (.char c :: xs)) (range : 65 ≤ c.toNat ∧ c.toNat < 91)
    (lo : reserve p + 818000 ≤ gas) :
    Sim (respond s p (splitArgs (.char c :: xs)).2 (assignment (splitArgs (.char c :: xs)).1))
      (exec gas pc%L.assign m) := by
  have alpha := (upperChar (shape.shape.char rfl)).mpr range
  have len := Nat.le_trans (size_le (List.suffix_cons _ _)) cur.bound
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+6*size xs+24+1 := ⟨gas-(25+6*size xs), by omega⟩
  obtain ⟨g, t, ys, k, i, fuel, step, fr, out, spelling, letter, _, pos⟩ :=
    Expression.Scalar.call cur shape range pc%L.assign_4 j
  change exec (j+6*size xs+24) pc%L.scalar (m.put .X30 pc%L.assign_4) = _ at step
  rw [more (step%L.assign _), step, parsedName spelling alpha range, ← spelling.used.rest, letter]
  exact right ops (h.keep fr) out spelling.shape pos (by omega)

private theorem bad (cur : Cursor stop xs m) (shape : Reach xs) (invalid : ¬letter (head xs)) :
    assignment (splitArgs xs).1 = .error .syntaxError := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [splitArgs, Spec.Parser.splitStatement.split]
    split
    · rfl
    split
    · rfl
    cases x with
    | char c =>
      have no := mt (Expression.Scalar.nameTest cur).mpr invalid
      have alpha : c.isAlpha = false := Bool.eq_false_iff.mpr (mt (upperChar (shape.shape.char rfl)).mp no)
      simp [assignment, alpha]; rfl
    | _ => rfl

private theorem args (ops : Expression.Operators) (h : Status s p stop m) (cur : Cursor stop xs m) (shape : Reach xs)
    (lo : reserve p + 818000 ≤ gas) :
    Sim (respond s p (splitArgs xs).2 (assignment (splitArgs xs).1)) (exec gas pc%L.assign m) := by
  by_cases valid : letter (head xs)
  · have eq := valid
    unfold letter at eq
    obtain ⟨ys, e⟩ := (head_char (b := head xs) cur.ok (by omega) (by omega)).mp rfl
    generalize head xs = b at valid e
    subst xs
    exact left ops h cur shape (by rw [Reader.char_code]; exact valid) lo
  obtain ⟨u, rfl⟩ : ∃ u, gas = u+4+1 := ⟨gas-5, by omega⟩
  have link : Frame m (m.put .X30 pc%L.assign_4) [.X30] := Frame.refl.put (by decide)
  obtain ⟨g, t, fuel, step, ft⟩ := Expression.Scalar.validate (cur.keep link) u
  rw [ite_eq_right valid] at step
  rw [more (step%L.assign _), step, bad cur shape valid]
  exact diagnostic .syntaxError ((h.keep link).keep ft) (by omega)

theorem explicitLet (ops : Expression.Operators) : Handle (.keyword .letVar) := by
  intro s p stop gas m xs h start _ cur lo
  have room := Expression.enough p
  unfold capacity at room
  have shape := h.tokens start
  have len := Nat.le_trans (size_le (List.suffix_cons _ _)) cur.bound
  have used : leading (packed xs) ≤ size xs := leading_le _
  obtain ⟨u, rfl⟩ : ∃ u, gas = u+5+leading (packed xs)*5+2 :=
    ⟨gas-(7+leading (packed xs)*5), by omega⟩
  obtain ⟨t, read, ft, next⟩ := nextCall cur.toBuffer cur.ptr rfl pc%L.assign u
  change exec (u+5+leading (packed xs)*5+1) pc%L.nextChar (m.put .X30 pc%L.assign) = _ at read
  change Sim _ (exec _ pc%L.let m)
  rw [perform start (by decide), more (step%L.let _), read]
  exact args ops (h.keep ft) next shape.tail.spaces (by omega)

theorem implicitLet (ops : Expression.Operators) (c : Char) (range : 65 ≤ c.toNat ∧ c.toNat < 91) : Handle (.char c) := by
  intro s p stop gas m xs h start plain cur lo
  have room := Expression.enough p
  unfold capacity at room
  have shape := h.tokens start
  have parse : Spec.execute .terminal s p =
      respond s p (splitArgs (.char c :: xs)).2 (assignment (splitArgs (.char c :: xs)).1) := by
    rw [Spec.execute, implicitParse start (by intro eq; exact plain (by rw [eq]))]
    cases assignment (splitArgs (.char c :: xs)).1 <;> rfl
  rw [parse, tokenPC, ite_eq_left range]
  exact left ops h cur shape range (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Assignment
