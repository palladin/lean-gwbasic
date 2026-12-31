import GWBasic.Proofs.Interactive.Expression.Incoming
import GWBasic.Proofs.Interactive.Expression.Precedence

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value)
open Spec.Parser (operator?)
open Packed

variable {n : Nat} {xs : Code}

private theorem moduloHead (ok : Store.CodeOK xs) (hit : head xs = 243) :
    ∃ tail, xs = .keyword .modulo :: tail := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [head_cons] at hit
    refine ⟨xs,?_⟩
    cases x with
    | keyword k => cases k <;> first | rfl | contradiction
    | char c =>
      have printable := ok c (by simp)
      have eq := Store.printable_byte printable
      change c.toNat.toUInt8 = 243 at hit
      rw [hit] at eq
      change 243 = c.toNat at eq
      unfold Store.Printable at printable
      omega
    | numeric v => cases v <;> simp [Store.tag,tokenBytes,Value.kind] at hit
    | _ => contradiction

/-- If the next token is an operator of level i, the parser cannot
already have passed that level. Its machine priority is 32 + i. -/
private theorem operatorBound {t : Spec.Token} (ready : TermReady n xs) (le : n ≤ 5)
    (level : Nat) (start : ∃ tail, xs = t :: tail)
    (priority : incoming (Store.tag t) = .ofNat 64 (32 + level) := by rfl)
    (small : level ≤ 4 := by decide)
    (present : ∀ tail, operator? (level + 1) (splitArgs (t :: tail)).1 ≠ none := by
      intro tail
      rw [split_cons _ (by decide) (by decide) (by decide)]
      intro absent
      first | contradiction
            | simp only [operator?] at absent; split at absent <;> contradiction) :
    BitVec.ofNat 64 (32+n) ≤ incoming (head xs) := by
  obtain ⟨tail, rfl⟩ := start
  have bound : n ≤ level := Nat.le_of_not_gt fun lt => present tail (ready level lt)
  rw [head_cons, priority]
  exact (Store.ofNat_ge (by omega) (by omega)).mpr (by omega)

theorem priorityBound (ok : Store.CodeOK xs) (ready : TermReady n xs) (le : n ≤ 5) :
    BitVec.ofNat 64 (32+n) ≤ incoming (head xs) := by
  by_cases stop : incoming (head xs) = 37
  · rw [stop]
    exact (Store.ofNat_ge (y := 37) (by omega) (by decide)).mpr (by omega)
  have operators : ∀ b : UInt8, incoming b ≠ 37 →
      b = 42 ∨ b = 47 ∨ b = 92 ∨ b = 243 ∨ b = 43 ∨ b = 45 ∨ b = 60 ∨ b = 61 ∨ b = 62 :=
    by decide +kernel
  have char {b : UInt8} (hit : head xs = b) (lo : 32 ≤ b.toNat := by decide)
      (hi : b.toNat ≤ 126 := by decide) : ∃ tail, xs = .char (Char.ofNat b.toNat) :: tail :=
    (head_char ok lo hi).mp hit
  rcases operators _ stop with hit | hit | hit | hit | hit | hit | hit | hit | hit
  · exact operatorBound ready le 0 (char hit)
  · exact operatorBound ready le 0 (char hit)
  · exact operatorBound ready le 1 (char hit)
  · exact operatorBound ready le 2 (moduloHead ok hit)
  · exact operatorBound ready le 3 (char hit)
  · exact operatorBound ready le 3 (char hit)
  · exact operatorBound ready le 4 (char hit)
  · exact operatorBound ready le 4 (char hit)
  · exact operatorBound ready le 4 (char hit)

theorem incomingBound : ∀ b : UInt8, incoming b ≤ 37 := by decide +kernel

theorem finishGroup : FinishGroup := by
  intro s p stop st xs m gas v h val ready outer
  have delimiter : incoming (head xs) = 37 :=
    BitVec.eq_of_toNat_eq <| Nat.le_antisymm (incomingBound _)
      (priorityBound h.cur.ok ready (by decide))
  obtain ⟨k,t,fuel,run,ctx,out,tag⟩ := peekBoundary h val outer (gas+36)
  obtain ⟨j,rfl⟩ := splitGas k 25
  obtain ⟨g,u,left,step,fr,_⟩ := comparePriority ctx.cur.val tag j
  rw [nextPC,delimiter,ite_eq_left rfl,ite_eq_left (by decide)] at step
  exact ⟨g,u,by omega,run.trans step,ctx.keep fr,out.frame fr⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
