import GWBasic.Proofs.Interactive.Expression.Next

/-! Address calculation for both loads and assignment targets. Suffixes
must be adjacent. A space before a suffix ends the variable name. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}

namespace Scalar

verify_pc L.scalar .. L.doubleSlot_8

variable {i : Fin 26} {c : Char}

abbrev regs : List XReg := [.X1,.X4,.X15,.X19,.X20,.X27]

abbrev letter (b : UInt8) := 65 ≤ b.toNat ∧ b.toNat < 91

private theorem letters : Test.Chain .X1 pc%L.scalar_16 pc%L.scalar [⟨.lt,65,pc%L.syntax⟩,⟨.ge,91,pc%L.syntax⟩] := by
  test_chain L.scalar to L.scalar_16

theorem validate (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.scalar m =
      exec g (if letter (head xs) then pc%L.scalar_16 else pc%L.syntax) t ∧ Frame m t [] := by
  obtain ⟨g, t, lo, run, fr, _⟩ := cur.tests letters gas
  have eq : ∀ b : UInt8, Test.select pc%L.scalar_16 (CPU.widen b) [⟨.lt,65,pc%L.syntax⟩,⟨.ge,91,pc%L.syntax⟩] =
      if letter b then pc%L.scalar_16 else pc%L.syntax := by decide +kernel
  rw [eq] at run
  exact ⟨g, t, lo, run, fr⟩

theorem nameTest (cur : Cursor stop (.char c :: xs) m) :
    letter (head (.char c :: xs)) ↔ 65 ≤ c.toNat ∧ c.toNat < 91 := by
  have eq : (head (.char c :: xs)).toNat = c.toNat := Store.printable_byte (cur.ok c (by simp))
  rw [letter, eq]

private theorem index (cur : Cursor stop (.char c :: xs) m) (letter : c.toNat = 65+i.val)
    (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.scalar_16 m = exec gas pc%L.scalar_32 t ∧ Frame m t regs ∧ Cursor stop xs t ∧
      t.get .X19 = .ofNat 64 i.val := by
  have code : (head (.char c :: xs)).toNat = c.toNat := Store.printable_byte (cur.ok c (by simp))
  have sub : m.get .X1 - 65 = .ofNat 64 i.val := by
    rw [cur.val, widen_nat, code, letter, Nat.add_comm 65, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have buf := cur.toBuffer.tail
  have pos := cur.toBuffer.nextPtr cur.ptr rfl
  execute_pc L.scalar_16 .. L.scalar_28
  simp only [get_put, ite_true, ite_false, reduceCtorEq, read_put, sub, pos, small_mask buf.fits, buf.read]
  refine ⟨_, rfl, ?_, ⟨buf.keep rfl, ?_, ?_⟩, ?_⟩
  · keep_registers
  all_goals simp [get_put]

private theorem suffixes : Test.Chain .X1 pc%L.scalar_48 pc%L.scalar_32 [⟨.eq,37,pc%L.integerSlot⟩,⟨.eq,35,pc%L.doubleSlot⟩] := by
  test_chain L.scalar_32 to L.scalar_48

def suffix (b : UInt8) : Option NumericType :=
  if b = 37 then some .integer else if b = 35 then some .double
  else if b = 33 then some .single else none

private theorem layout (kind : NumericType) (ix : m.get .X19 = .ofNat 64 i.val)
    (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) (match kind with
        | .integer => pc%L.integerSlot | .single => pc%L.scalar_48 | .double => pc%L.doubleSlot) m =
      exec g (if kind = .single ∧ head xs ≠ 33 then pc%L.skipSpace else pc%L.nextChar) t ∧
      Frame m t [.X15,.X19,.X20] ∧ t.get .X15 = width kind ∧ t.get .X19 = .ofNat 64 (slot i kind) := by
  cases kind with
  | integer =>
    execute_pc L.integerSlot .. L.integerSlot_12
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put]; rfl
    · simp [get_put, ix, slot, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft, BitVec.ofNat_add, BitVec.ofNat_mul]
      all_goals rw [BitVec.mul_comm]; rfl
  | double =>
    execute_pc L.doubleSlot .. L.doubleSlot_8
    refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put]; rfl
    · simp [get_put, ix, slot, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft, BitVec.ofNat_add, BitVec.ofNat_mul]
      all_goals rw [BitVec.mul_comm]; rfl
  | single =>
    execute_pc L.scalar_48 .. L.scalar_64
    have test : (m.get .X1 == 33) = true ↔ head xs = 33 := by
      rw [cur.val, beq_iff_eq]; exact Scan.byte_eq (v := 33)
    simp only [compared_eq, get_put, ite_true, ite_false, reduceCtorEq, test, true_and]
    by_cases bang : head xs = 33
    · rw [ite_eq_left bang, ite_eq_right (not_not_intro bang)]
      refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
      · keep_registers
      · simp [get_compared, get_put]; rfl
      · simp [get_compared, get_put, ix, slot, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft,
          BitVec.ofNat_add, BitVec.ofNat_mul]
        all_goals rw [BitVec.mul_comm]; rfl
    · rw [ite_eq_right bang, ite_eq_left bang, more (step%L.scalar_68 _)]
      refine ⟨_, _, by omega, rfl, ?_, ?_, ?_⟩
      · keep_registers
      · simp [get_compared, get_put]; rfl
      · simp [get_compared, get_put, ix, slot, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft,
          BitVec.ofNat_add, BitVec.ofNat_mul]
        all_goals rw [BitVec.mul_comm]; rfl

private theorem locate (ix : m.get .X19 = .ofNat 64 i.val) (cur : Cursor stop xs m) (gas : Nat) :
    let k := (suffix (head xs)).getD .single
    ∃ g t, gas ≤ g ∧ exec (gas+10) pc%L.scalar_32 m =
      exec g (if (suffix (head xs)).isSome then pc%L.nextChar else pc%L.skipSpace) t ∧
      Frame m t [.X15,.X19,.X20] ∧ t.get .X15 = width k ∧ t.get .X19 = .ofNat 64 (slot i k) := by
  obtain ⟨g, a, lo, test, fr, next⟩ := cur.tests suffixes (gas+6)
  obtain ⟨j, rfl⟩ := splitGas g 6
  let k := (suffix (head xs)).getD .single
  obtain ⟨u, t, fuel, step, ft, fmt, pos⟩ := layout k ((fr.reg _ (by decide)).trans ix) next j
  have select : ∀ b : UInt8, Test.select pc%L.scalar_48 (CPU.widen b) [⟨.eq,37,pc%L.integerSlot⟩,⟨.eq,35,pc%L.doubleSlot⟩] =
      (match (suffix b).getD .single with | .integer => pc%L.integerSlot | .single => pc%L.scalar_48 | .double => pc%L.doubleSlot) := by
    decide +kernel
  have dest : ∀ b : UInt8,
      (if (suffix b).getD .single = .single ∧ b ≠ 33 then (pc%L.skipSpace : Int64) else pc%L.nextChar) =
      (if (suffix b).isSome then pc%L.nextChar else pc%L.skipSpace) := by decide +kernel
  rw [select] at test
  refine ⟨u, t, by omega, ?_, (fr.weaken (by decide)).trans ft, fmt, pos⟩
  rw [← dest]
  exact test.trans step

structure Spelling (c : Char) (xs ys : Code) (k : NumericType) : Prop where
  parse : Spec.Parser.variableName c (splitArgs xs).1 = (⟨c,k⟩, (splitArgs ys).1)
  whole : Spec.Parser.variableName c xs = (⟨c,k⟩,ys)
  used : Consumed (.char c :: xs) ys
  shape : Reach ys
  free : spaces ys = ys

private theorem adjacent {k : NumericType} (shape : Reach xs) (cur : Cursor stop xs m)
    (adj : suffix (head xs) = some k) :
    ∃ ch ys, xs = .char ch :: ys ∧
      Spec.Parser.variableName c (splitArgs xs).1 = (⟨c,k⟩, (splitArgs (spaces ys)).1) ∧
      Spec.Parser.variableName c xs = (⟨c,k⟩,spaces ys) ∧ Consumed xs ys ∧ Reach (spaces ys) := by
  unfold suffix at adj
  split at adj
  · rename_i eq
    cases adj
    obtain ⟨ys, e⟩ : ∃ tail, xs = .char '%' :: tail :=
      (head_char (b := 37) cur.ok (by decide) (by decide)).mp eq
    subst xs
    exact ⟨_, ys, rfl, by rw [split_cons _ (by decide) (by decide) (by decide), split_spaces]; rfl,
      rfl, Consumed.one _ _, shape.tail.spaces⟩
  split at adj
  · rename_i eq
    cases adj
    obtain ⟨ys, e⟩ : ∃ tail, xs = .char '#' :: tail :=
      (head_char (b := 35) cur.ok (by decide) (by decide)).mp eq
    subst xs
    exact ⟨_, ys, rfl, by rw [split_cons _ (by decide) (by decide) (by decide), split_spaces]; rfl,
      rfl, Consumed.one _ _, shape.tail.spaces⟩
  split at adj
  · rename_i eq
    cases adj
    obtain ⟨ys, e⟩ : ∃ tail, xs = .char '!' :: tail :=
      (head_char (b := 33) cur.ok (by decide) (by decide)).mp eq
    subst xs
    exact ⟨_, ys, rfl, by rw [split_cons _ (by decide) (by decide) (by decide), split_spaces]; rfl,
      rfl, Consumed.one _ _, shape.tail.spaces⟩
  cases adj

private theorem implicitType (cur : Cursor stop xs m) (adj : suffix (head xs) = none) :
    Spec.Parser.variableName c (splitArgs xs).1 = (⟨c,.single⟩, (splitArgs (spaces xs)).1) := by
  have int : ¬begins (.char '%') (splitArgs xs).1 := by
    rw [← show head xs = 37 ↔ begins (.char '%') (splitArgs xs).1 from
      split_begins (b := 37) cur.ok (by decide) (by decide) (by decide) (by decide)]
    intro eq; rw [eq] at adj; cases adj
  have dbl : ¬begins (.char '#') (splitArgs xs).1 := by
    rw [← show head xs = 35 ↔ begins (.char '#') (splitArgs xs).1 from
      split_begins (b := 35) cur.ok (by decide) (by decide) (by decide) (by decide)]
    intro eq; rw [eq] at adj; cases adj
  have one : ¬begins (.char '!') (splitArgs xs).1 := by
    rw [← show head xs = 33 ↔ begins (.char '!') (splitArgs xs).1 from
      split_begins (b := 33) cur.ok (by decide) (by decide) (by decide) (by decide)]
    intro eq; rw [eq] at adj; cases adj
  rw [split_spaces, Spec.Parser.variableName]
  · exact fun ys e => int ⟨ys,e⟩
  · exact fun ys e => dbl ⟨ys,e⟩
  · exact fun ys e => one ⟨ys,e⟩

private theorem implicitWhole (adj : suffix (head xs) = none) :
    Spec.Parser.variableName c xs = (⟨c,.single⟩,spaces xs) := by
  rw [Spec.Parser.variableName]
  all_goals intro ys e; rw [e] at adj; cases adj

theorem plain {c : Char} (letter : 65 ≤ c.toNat ∧ c.toNat < 91) :
    c ≠ ':' ∧ c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ ' ' ∧ c ≠ '+' ∧ c ≠ '-' ∧ c ≠ '(' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst c <;> contradiction

theorem call (cur : Cursor stop (.char c :: xs) m) (shape : Reach (.char c :: xs))
    (name : 65 ≤ c.toNat ∧ c.toNat < 91) (pc : Int64) (gas : Nat) :
    ∃ g t ys k, ∃ i : Fin 26, gas + 6*size ys ≤ g ∧
      exec (gas+6*size xs+24) pc%L.scalar (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Frame m t (.X30 :: regs) ∧ Cursor stop ys t ∧ Spelling c xs ys k ∧
      c = Char.ofNat (65+i.val) ∧ t.get .X15 = width k ∧ t.get .X19 = .ofNat 64 (slot i k) := by
  let i : Fin 26 := ⟨c.toNat-65, by omega⟩
  have num : c.toNat = 65+i.val := by simp [i]; omega
  have char : c = Char.ofNat (65+i.val) := by rw [← num, Char.ofNat_toNat]
  have no := plain name
  have ate := Consumed.one (.char c) xs (by simp [no.1]) (by simp [no.2.1]) (by simp [no.2.2.1])
  have tail := shape.tail (by simp [Lexical.stepMode, no.2.2.1, no.2.1])
  let a := m.put .X30 pc.toUInt64.toBitVec
  have link : Frame m a [.X30] := Frame.refl.put (by decide)
  have ret : CPU.returnPC a .X30 = pc := by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]
  obtain ⟨g, b, low, run, fr⟩ := validate (cur.keep link) (gas+6*size xs+20)
  rw [ite_eq_left ((nameTest cur).mpr name)] at run
  obtain ⟨j, rfl⟩ : ∃ j, g = j+10+4 := ⟨g-14, by omega⟩
  obtain ⟨d, step, fd, rest, ix⟩ := index ((cur.keep link).keep fr) num (j+10)
  obtain ⟨l, u, fuel, branch, fu, fmt, pos⟩ := locate ix rest j
  have prior : Frame a u regs :=
    ((fr.weaken (by decide)).trans fd).trans (fu.weaken (by decide))
  have before : Frame m u (.X30 :: regs) := (link.weaken (by decide)).trans (prior.weaken (by decide))
  have after := rest.keep fu
  rw [run, step, branch]
  cases adj : suffix (head xs) with
  | none =>
    rw [adj] at fmt pos
    have le := leading_size after.ok
    obtain ⟨q, rfl⟩ : ∃ q, l = q+5+leading (packed xs)*5 :=
      ⟨l-(5+leading (packed xs)*5), by omega⟩
    obtain ⟨t, read, ft, out⟩ := skip after.toBuffer after.ptr q
    rw [prior.ret, ret] at read
    exact ⟨q, t, spaces xs, .single, i, by omega, read, before.trans (ft.weaken (by decide)), out,
      ⟨implicitType after adj, implicitWhole adj, ate.spaces, tail.spaces, spaces_twice _⟩, char,
      (ft.reg _ (by decide)).trans fmt, (ft.reg _ (by decide)).trans pos⟩
  | some k =>
    rw [adj] at fmt pos
    obtain ⟨ch, ys, rfl, parse, whole, sub, shape⟩ := adjacent (c := c) tail after adj
    have le := leading_size after.ok.tail
    have sz := size_le sub.suffix
    obtain ⟨q, rfl⟩ : ∃ q, l = q+5+leading (packed ys)*5+1 :=
      ⟨l-(6+leading (packed ys)*5), by omega⟩
    obtain ⟨t, read, ft, out⟩ := next after.toBuffer after.ptr rfl q
    rw [prior.ret, ret] at read
    exact ⟨q, t, spaces ys, k, i, by omega, read, before.trans (ft.weaken (by decide)), out,
      ⟨parse, whole, ate.trans sub.spaces, shape, spaces_twice _⟩, char,
      (ft.reg _ (by decide)).trans fmt, (ft.reg _ (by decide)).trans pos⟩

/-- INPUT and FOR both parse a variable at a statement boundary. -/
theorem noName (cur : Cursor stop xs m) (shape : Reach xs) (bad : ¬letter (head xs)) :
    Spec.variable? (splitArgs xs).1 = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [splitArgs,Spec.Parser.splitStatement.split]
    split
    · rfl
    split
    · rfl
    cases x with
    | char c =>
      have no := mt (nameTest cur).mpr bad
      have alpha : c.isAlpha = false := Bool.eq_false_iff.mpr (mt (upperChar (shape.shape.char rfl)).mp no)
      simp [Spec.variable?, alpha]
    | _ => rfl

theorem parsedName {c : Char} {kind : NumericType} (shape : Reach (.char c :: xs))
    (name : 65 ≤ c.toNat ∧ c.toNat < 91) (sp : Spelling c xs ys kind) :
    Spec.variable? (splitArgs (.char c :: xs)).1 = some (⟨c,kind⟩,(splitArgs ys).1) := by
  have no := plain name
  rw [split_cons _ (by simp [no.1]) (by simp [no.2.1]) (by simp [no.2.2.1])]
  simp [Spec.variable?, (upperChar (shape.shape.char rfl)).mpr name, sp.parse]

end Scalar

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
