import GWBasic.Proofs.Interactive.Expression.Digits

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

verify_pc L.integerDigit_28 .. L.integerDigit_44
verify_pc L.firstBasedDigit .. L.accumulate_4

def Base.test : Base → Int64
  | .decimal => pc%L.integerDigit_28
  | _ => pc%L.firstBasedDigit

def Base.acc : Base → Int64
  | .decimal => pc%L.integerDigit
  | _ => pc%L.accumulate_8

def Base.finishPC : Base → Int64
  | .decimal => pc%L.atomEnd
  | _ => pc%L.basedEnd

def Base.ready (r : Base) (m : CPU.State) := r ≠ .decimal → m.get .X8 = .ofNat 64 r.radix

theorem Base.ready_keep (ready : r.ready m) (fr : Frame m t rs)
    (keep : XReg.X8 ∉ rs := by decide) : r.ready t :=
  fun ne => (fr.reg _ keep).trans (ready ne)

def Decoded (r : Base) (m : CPU.State) (d : Nat) :=
  if r = .decimal then m.get .X1 = .ofNat 64 (48+d) else m.get .X22 = .ofNat 64 d

private theorem decTests : Test.Chain .X1 pc%L.integerDigit_44 pc%L.integerDigit_28 [⟨.lt,48,pc%L.atomEnd⟩,⟨.lt,58,pc%L.integerDigit⟩] := by
  test_chain L.integerDigit_28 to L.integerDigit_44

private theorem decimal (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.integerDigit_28 m =
      exec g (if (decode .decimal (head xs)).isSome then pc%L.integerDigit else pc%L.atomEnd) t ∧
      Frame m t [.X22] ∧ ∀ d, decode .decimal (head xs) = some d → Decoded .decimal t d := by
  have eq : ∀ b : UInt8, Test.select pc%L.integerDigit_44 (CPU.widen b) [⟨.lt,48,pc%L.atomEnd⟩,⟨.lt,58,pc%L.integerDigit⟩] =
      if Reader.digit b then pc%L.integerDigit else if b.toNat < 48 then pc%L.atomEnd else pc%L.integerDigit_44 := by decide +kernel
  obtain ⟨g, t, lo, run, fr, after⟩ := cur.tests decTests (gas+1)
  rw [eq] at run
  rw [decimalDigit]
  by_cases dig : Reader.digit (head xs)
  · rw [ite_eq_left dig] at run ⊢
    refine ⟨g, t, by omega, run, fr.weaken (by decide), ?_⟩
    intro d h; cases h
    change t.get .X1 = _
    rw [after.val, widen_nat, Nat.add_sub_of_le dig.1]
  rw [ite_eq_right dig] at run ⊢
  obtain ⟨j, rfl⟩ := splitGas g 1
  split at run
  · exact ⟨j+1, t, by omega, run, fr.weaken (by decide), fun _ h => nomatch h⟩
  · rw [more (step%L.integerDigit_44 _)] at run
    exact ⟨j, t, by omega, run, fr.weaken (by decide), fun _ h => nomatch h⟩

private def basedTests : List Test.Case :=
  [⟨.lt,48,pc%L.hexLetter⟩,⟨.lt,58,pc%L.digitValue⟩,⟨.lt,65,pc%L.basedEnd⟩,⟨.ge,71,pc%L.basedEnd⟩]

private theorem first : Test.Chain .X1 pc%L.hexLetter_16 pc%L.firstBasedDigit basedTests := by
  test_chain L.firstBasedDigit to L.hexLetter_16

private theorem second : Test.Chain .X1 pc%L.hexLetter_16 pc%L.hexLetter [⟨.lt,65,pc%L.basedEnd⟩,⟨.ge,71,pc%L.basedEnd⟩] := by
  test_chain L.hexLetter to L.hexLetter_16

private def raw (b : UInt8) : Option Word :=
  if 48 ≤ b.toNat ∧ b.toNat < 58 then some (CPU.widen b-48)
  else if 65 ≤ b.toNat ∧ b.toNat < 71 then some (CPU.widen b-55) else none

private theorem prepare (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+14) pc%L.firstBasedDigit m =
      exec g (if (raw (head xs)).isSome then pc%L.accumulate else pc%L.basedEnd) t ∧
      Frame m t [.X22] ∧ ∀ v, raw (head xs) = some v → t.get .X22 = v := by
  have select : ∀ b : UInt8, Test.select pc%L.hexLetter_16 (CPU.widen b) basedTests =
      if 48 ≤ b.toNat ∧ b.toNat < 58 then pc%L.digitValue else if 65 ≤ b.toNat ∧ b.toNat < 71 then pc%L.hexLetter_16
      else if b.toNat < 48 then pc%L.hexLetter else pc%L.basedEnd := by decide +kernel
  obtain ⟨g, t, fuel, run, fr, next⟩ := cur.tests first (gas+6)
  rw [select] at run
  obtain ⟨j, rfl⟩ := splitGas g 2
  unfold raw
  by_cases dig : 48 ≤ (head xs).toNat ∧ (head xs).toNat < 58
  · rw [ite_eq_left dig] at run ⊢
    rw [more (step%L.digitValue _), next.val] at run
    exact ⟨j+1, _, by omega, run, (fr.weaken (by decide)).put (by decide),
      by intro v e; cases e; simp [get_put]⟩
  rw [ite_eq_right dig] at run ⊢
  by_cases hex : 65 ≤ (head xs).toNat ∧ (head xs).toNat < 71
  · rw [ite_eq_left hex] at run ⊢
    rw [more (step%L.hexLetter_16 _), next.val, more (step%L.hexLetter_20 _)] at run
    exact ⟨j, _, by omega, run, (fr.weaken (by decide)).put (by decide),
      by intro v e; cases e; simp [get_put]⟩
  rw [ite_eq_right hex] at run ⊢
  split at run
  · rename_i low
    obtain ⟨k, rfl⟩ := splitGas j 2
    obtain ⟨u, b, lo, step, ft, _⟩ := next.tests second k
    have eq : ∀ b : UInt8, b.toNat < 48 →
        Test.select pc%L.hexLetter_16 (CPU.widen b) [⟨.lt,65,pc%L.basedEnd⟩,⟨.ge,71,pc%L.basedEnd⟩] = pc%L.basedEnd := by decide +kernel
    rw [eq _ low] at step
    exact ⟨u, b, by omega, run.trans step, (fr.trans ft).weaken (by decide), fun _ h => nomatch h⟩
  · exact ⟨j+2, _, by omega, run, fr.weaken (by decide), fun _ h => nomatch h⟩

private theorem accepted (other : r ≠ .decimal) : ∀ b : UInt8, decode r b =
    (raw b).bind (fun v => if v < BitVec.ofNat 64 r.radix then some v.toNat else none) := by
  cases r with
  | decimal => contradiction
  | _ => decide +kernel

theorem choose (cur : Cursor stop xs m) (ready : r.ready m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+16) r.test m =
      exec g (if (decode r (head xs)).isSome then r.acc else r.finishPC) t ∧
      Frame m t [.X22] ∧ ∀ d, decode r (head xs) = some d → Decoded r t d := by
  by_cases dec : r = .decimal
  · subst r
    obtain ⟨g, t, lo, run, fr, out⟩ := decimal cur (gas+11)
    exact ⟨g, t, by omega, run, fr, out⟩
  have addr : r.test = pc%L.firstBasedDigit ∧ r.acc = pc%L.accumulate_8 ∧ r.finishPC = pc%L.basedEnd := by
    cases r <;> first | contradiction | decide
  obtain ⟨g, a, lo, run, fr, val⟩ := prepare cur (gas+2)
  obtain ⟨j, rfl⟩ := splitGas g 2
  rw [addr.1, addr.2.1, addr.2.2, run, accepted dec]
  cases eq : raw (head xs) with
  | none => exact ⟨j+2, a, by omega, rfl, fr, fun _ h => nomatch h⟩
  | some v =>
    simp only [Option.isSome_some, ite_true, Option.bind_some]
    execute_pc L.accumulate .. L.accumulate_4
    have test : (compared a .X22 (a.get .X8 <<< 0)).ge = true ↔ BitVec.ofNat 64 r.radix ≤ v := by
      rw [compared_ge, decide_eq_true_eq, BitVec.shiftLeft_zero, val _ eq, fr.reg _ (by decide), ready dec]
    by_cases ok : v < BitVec.ofNat 64 r.radix
    · have lt : ¬ BitVec.ofNat 64 r.radix ≤ v := by rw [BitVec.lt_def] at ok; rw [BitVec.le_def]; omega
      rw [ite_eq_right (mt test.mp lt)]
      simp only [ite_eq_left ok]
      refine ⟨j, _, by omega, rfl, fr.cmp, ?_⟩
      intro d e; cases e
      rw [Decoded, ite_eq_right dec, get_compared, val _ eq, BitVec.ofNat_toNat]; simp
    · have le : BitVec.ofNat 64 r.radix ≤ v := by rw [BitVec.lt_def] at ok; rw [BitVec.le_def]; omega
      rw [ite_eq_left (test.mpr le)]
      simp only [ite_eq_right ok]
      exact ⟨j, _, by omega, rfl, fr.cmp, fun _ h => nomatch h⟩

end Radix

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
