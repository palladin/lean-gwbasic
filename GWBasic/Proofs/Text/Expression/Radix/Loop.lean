import GWBasic.Proofs.Text.Expression.Radix.Finish

/-! Run the digit loop with a natural-number accumulator. Overflow is
reported on the first invalid update, even if more digits follow. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Core AArch64
open Interactive.Entry (Frame located get_put splitGas afterSpaces leading inspect read_put)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow.Expression.Radix (Acc Decoded)
open Interactive.Entry.Scan.Extended (exec more region)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix (choose accumulate word positive)
open Kraken.AArch64 (MachineState XReg)
open Statement (Changes)
open Control.Path (nextRegs)
open Control.Reference (keep)

open Interactive.Entry.Scan.Extended.Flow.Expression.Radix.Base (test acc finishPC morePC)

variable {s t : CPU.State} {b : UInt8} {gas last need : Nat} {pc dst : Int64}

def price (cs : List Char) (xs : Code) :=
  25 + 36 * cs.length + (if cs.isEmpty then 0 else leading (packed xs)*5)

def Loop (base : Base) (cs : List Char) (xs : Code) (last need : Nat) :=
  ∀ {s n gas}, Acc base n s → n < base.limit → Cursor last (packed (spaces (seq cs xs))) s →
    need + price cs xs ≤ gas →
    Outcome last need base (value base n cs) xs s (exec gas (resumePC base (seq cs xs)) s)

theorem one {d : Nat} (span : Span base (c::cs) xs) (valid : Tokens (seq (c::cs) xs))
    (cur : Cursor last (packed (seq (c::cs) xs)) s) (a : Acc base n s) (fit : n < base.limit)
    (test : Spec.Parser.digit base.radix (.char c) = some d) (small : d < base.radix)
    (decoded : Decoded base s d) (ih : Loop base cs xs last need)
    (lo : need + 25 + 36 * cs.length + leading (packed xs)*5 + 20 ≤ gas) :
    Outcome last need base (value base n (c::cs)) xs s (exec gas (acc base) s) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨g,t,le,path,fr,next⟩ := accumulate a fit decoded small j
  rw [value,test,Option.getD_some,path]
  apply Outcome.pre (fr.weaken (by decide))
  by_cases ok : n*base.radix+d < base.limit
  case neg =>
    have bad : ¬value base (n*base.radix+d) cs < base.limit :=
      fun h => ok (Nat.lt_of_le_of_lt span.tail.bound h)
    rw [ite_eq_right ok]
    unfold Outcome endpoint
    rw [ite_eq_right bad]
    exact ⟨g,t,by omega,rfl,.refl,fun h => False.elim (bad h)⟩
  rw [ite_eq_left ok]
  have pay : need + price cs xs + 12 + leading (packed (seq cs xs))*5 ≤ g := by
    cases cs with
    | nil =>
      change need + price [] xs + 12 + leading (packed xs)*5 ≤ g
      simp only [price,List.isEmpty_nil,↓reduceIte];omega
    | cons d cs =>
      rw [span.tail.cost]
      simp only [price,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte];omega
  obtain ⟨k,rfl⟩ : ∃ k, g = k+12+leading (packed (seq cs xs))*5 :=
    ⟨g-(12+leading (packed (seq cs xs))*5),by omega⟩
  have tokens : Tokens (seq cs xs) := valid.tail
  have before : Cursor last (c.toNat.toUInt8::packed (seq cs xs)) t := keep cur fr
  obtain ⟨l,u,ge,run,fu,here⟩ := advance base before tokens k
  rw [run]
  exact Outcome.pre (fu.weaken (by decide)) (ih (next.keep fu) ok here (by omega))

theorem loop (span : Span base cs xs) (valid : Tokens (seq cs xs)) : Loop base cs xs last need := by
  induction cs with
  | nil =>
    intro s n gas a fit cur lo
    exact finish span valid cur a fit (by unfold price at lo;omega)
  | cons c cs ih =>
    intro s n gas a fit cur lo
    obtain ⟨d,test,digit,small⟩ := span.first
    rw [span.noSpace] at cur
    rw [span.back]
    simp only [price,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.length_cons] at lo
    obtain ⟨j,rfl⟩ := splitGas gas 16
    obtain ⟨g,t,le,path,fr,has⟩ := choose (ch := head (seq (c::cs) xs)) cur.head a.ready j
    rw [digit,Option.isSome_some,ite_eq_left rfl] at path
    rw [path]
    exact Outcome.pre (fr.weaken (by decide))
      (one span valid (keep cur fr) (a.keep fr) fit test small (has _ digit) (ih span.tail valid.tail)
        (by omega))

end GWBasic.Proofs.Text.Expression.Radix
