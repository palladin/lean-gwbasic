import GWBasic.Proofs.Interactive.Expression.Decode

/-! The two overflow checks differ at equality. A decimal 32768
overflows but a hexadecimal or octal 65535 is a valid word. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

namespace Radix

open Spec.Parser (unsigned digit)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}
variable {r : Base} {b : UInt8} {d : Nat} {original : Code}

verify_pc 10096 .. 10120
verify_pc 10240 .. 10296

def Base.morePC : Base → Int64
  | .decimal => 10120
  | _ => 10256

structure Acc (r : Base) (n : Nat) (m : CPU.State) : Prop where
  ready : r.ready m
  kind : m.get .X15 = 2
  sign : m.get .X23 = 0
  value : m.get .X17 = .ofNat 64 n

theorem Acc.keep (a : Acc r n m) (fr : Frame m t rs)
    (keep : ∀ q ∈ [XReg.X8,.X15,.X23,.X17], q ∉ rs := by decide) : Acc r n t :=
  ⟨Base.ready_keep a.ready fr (keep _ (by decide)), (fr.reg _ (keep _ (by decide))).trans a.kind,
    (fr.reg _ (keep _ (by decide))).trans a.sign, (fr.reg _ (keep _ (by decide))).trans a.value⟩

private theorem update (a : Acc r n m) (dval : Decoded r m d) (gas : Nat) :
    ∃ t, exec (gas+(if r = .decimal then 3 else 1)) r.acc m =
      exec gas (if r = .decimal then 10108 else 10244) t ∧
      Frame m t [.X0,.X17] ∧ Acc r (n*r.radix+d) t := by
  by_cases dec : r = .decimal
  · subst r
    rw [Decoded, ite_eq_left rfl] at dval
    rw [Base.acc, ite_eq_left rfl, ite_eq_left rfl]
    execute_pc 10096 .. 10104
    refine ⟨_, rfl, ?_, fun h => False.elim (h rfl), ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, a.kind]
    · simp [get_put, a.sign]
    · simp only [get_put, ite_false, ite_true, reduceCtorEq, a.value, dval, Base.radix,
        BitVec.ofNat_add, BitVec.ofNat_mul]
      rw [BitVec.add_comm (48#64), ← BitVec.add_assoc]
      exact BitVec.add_sub_cancel _ _
  · have pc : r.acc = 10240 := by cases r <;> first | contradiction | rfl
    rw [Decoded, ite_eq_right dec] at dval
    rw [pc, ite_eq_right dec, ite_eq_right dec, more (at10240 _)]
    refine ⟨_, rfl, Frame.refl.put (by decide), ?_, ?_, ?_, ?_⟩
    · intro ne; simp [get_put, a.ready ne]
    · simp [get_put, a.kind]
    · simp [get_put, a.sign]
    · simp [get_put, a.value, a.ready dec, dval, BitVec.ofNat_add, BitVec.ofNat_mul]

private theorem decimalCheck (a : Acc .decimal n m) (small : n < 2^64) (gas : Nat) :
    ∃ t, exec (gas+3) 10108 m = exec gas (if n < 32768 then 10120 else 11716) t ∧
      Frame m t [.X0] := by
  execute_pc 10108 .. 10116
  have cmp : 32768 ≤ m.get .X17 ↔ 32768 ≤ n := by
    rw [a.value]; exact Store.ofNat_ge (by decide) small
  simp only [compared_ge, get_put, ite_true, ite_false, reduceCtorEq, BitVec.shiftLeft_zero,
    decide_eq_true_eq, cmp]
  simp only [← Nat.not_le, ite_not]
  exact ⟨_, rfl, (Frame.refl.put (by decide)).cmp⟩

private theorem wordCheck (a : Acc r n m) (small : n < 2^64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) 10244 m =
      exec g (if n < 65536 then 10256 else 11716) t ∧ Frame m t [.X0] := by
  execute_pc 10244 .. 10252
  have cmp : 65535 ≤ m.get .X17 ↔ 65535 ≤ n := by
    rw [a.value]; exact Store.ofNat_ge (by decide) small
  simp only [compared_ge, get_put, ite_true, ite_false, reduceCtorEq, BitVec.shiftLeft_zero,
    decide_eq_true_eq, cmp]
  by_cases lt : n < 65535
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨_, _, by omega, rfl, (Frame.refl.put (by decide)).cmp⟩
  rw [ite_eq_left (by omega)]
  execute_pc 10284 .. 10292
  have eq : m.get .X17 = 65535 ↔ n = 65535 := by
    rw [a.value, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl
  simp only [compared_eq, get_put, get_compared, ite_true, ite_false, reduceCtorEq,
    BitVec.shiftLeft_zero, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, eq]
  by_cases edge : n = 65535
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), more (at10296 _)]
    refine ⟨_, _, by omega, rfl, ?_⟩
    keep_registers
  · rw [ite_eq_left edge, ite_eq_right (by omega)]
    refine ⟨_, _, by omega, rfl, ?_⟩
    keep_registers

theorem accumulate (a : Acc r n m) (fit : n < r.limit) (dval : Decoded r m d)
    (digit : d < r.radix) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) r.acc m =
      exec g (if n*r.radix+d < r.limit then r.morePC else 11716) t ∧
      Frame m t [.X0,.X17] ∧ Acc r (n*r.radix+d) t := by
  have bound : n*r.radix+d < 2^64 := by
    cases r <;> simp only [Base.radix, Base.limit] at * <;> omega
  by_cases dec : r = .decimal
  · subst r
    obtain ⟨b, step, fb, next⟩ := update a dval (gas+5)
    obtain ⟨t, run, ft⟩ := decimalCheck next bound (gas+2)
    exact ⟨gas+2, t, by omega, step.trans run, fb.trans (ft.weaken (by decide)), next.keep ft⟩
  obtain ⟨b, step, fb, next⟩ := update a dval (gas+7)
  rw [ite_eq_right dec, ite_eq_right dec] at step
  obtain ⟨g, t, lo, run, ft⟩ := wordCheck next bound gas
  have pc : r.morePC = 10256 ∧ r.limit = 65536 := by cases r <;> first | contradiction | decide
  rw [pc.1, pc.2]
  exact ⟨g, t, lo, step.trans run, fb.trans (ft.weaken (by decide)), next.keep ft⟩

theorem basedMore : DropOne 10256 10188 := by drop_one 10256 to 10188

theorem advance (r : Base) (cur : Cursor stop (x :: xs) m) (one : (tokenBytes x).length = 1)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7+leading (packed xs)*6) r.morePC m =
      exec g r.test t ∧ Frame m t nextRegs ∧ Cursor stop (spaces xs) t := by
  by_cases dec : r = .decimal
  · subst r
    obtain ⟨j, eq⟩ : ∃ j, gas+7+leading (packed xs)*6 = j+5+leading (packed xs)*5+2 ∧ gas ≤ j :=
      ⟨gas+leading (packed xs), by omega⟩
    obtain ⟨t, run, fr, out⟩ := nextCall cur.toBuffer cur.ptr one 10124 j
    rw [eq.1, Base.morePC, more (at10120 _)]
    exact ⟨j, t, eq.2, run, fr, out⟩
  have pc : r.morePC = 10256 ∧ r.test = 10188 := by cases r <;> first | contradiction | decide
  obtain ⟨t, run, fr, out⟩ := basedMore.run cur one (gas+2)
  rw [pc.1, pc.2, show gas+7+leading (packed xs)*6 = gas+2+4+leading (packed xs)*6+1 by omega]
  exact ⟨gas+2, t, by omega, run, fr.weaken (by decide), out⟩

end Radix

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
