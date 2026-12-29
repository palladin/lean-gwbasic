import GWBasic.Proofs.Interactive.Expression.Incoming
import GWBasic.Proofs.Interactive.Expression.Precedence

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value)
open Spec.Parser (operator?)
open Packed

variable {p : Spec.Cursor} {gas n : Nat} {xs : Code}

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

theorem priorityBound (ok : Store.CodeOK xs) (ready : TermReady n xs) (le : n ≤ 5) :
    BitVec.ofNat 64 (32+n) ≤ incoming (head xs) := by
  by_cases op : head xs = 42 ∨ head xs = 47 ∨ head xs = 92 ∨ head xs = 243 ∨ head xs = 43 ∨ head xs = 45 ∨ head xs = 60 ∨ head xs = 61 ∨ head xs = 62
  case neg =>
    simp only [not_or] at op
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := op
    simp only [incoming,h0,h1,h2,h3,h4,h5,h6,h7,h8,ite_false,or_self]
    exact (Store.ofNat_ge (y := 37) (by omega) (by decide)).mpr (by omega)
  rcases op with hit | hit | hit | hit | hit | hit | hit | hit | hit
  · have less : n ≤ 0 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 0 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 42) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      cases fail
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 32) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 0 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 0 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 47) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      cases fail
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 32) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 1 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 1 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 92) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      cases fail
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 33) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 2 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 2 (by omega)
      obtain ⟨tail,rfl⟩ := moduloHead ok hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      cases fail
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 34) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 3 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 3 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 43) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      cases fail
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 35) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 3 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 3 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 45) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      cases fail
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 35) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 4 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 4 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 60) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      simp only [operator?] at fail
      split at fail <;> contradiction
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 36) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 4 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 4 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 61) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      simp only [operator?] at fail
      split at fail <;> contradiction
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 36) (by omega) (by decide)).mpr (by omega)
  · have less : n ≤ 4 := by
      apply Nat.le_of_not_gt
      intro hn
      have fail := ready 4 (by omega)
      obtain ⟨tail,rfl⟩ := (head_char (b := 62) ok (by decide) (by decide)).mp hit
      rw [split_cons _ (by decide) (by decide) (by decide)] at fail
      simp only [operator?] at fail
      split at fail <;> contradiction
    rw [hit]; exact (Store.ofNat_ge (x := 32+n) (y := 36) (by omega) (by decide)).mpr (by omega)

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
