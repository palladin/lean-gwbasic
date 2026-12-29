import GWBasic.Proofs.Interactive.Loop.Encoding
import GWBasic.Proofs.Interactive.Control.Begin

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code Line)
open Store (start Ordered)
open Stack (Origin)

variable {s : Spec.State} {m : CPU.State} {stop : Nat} {xs ys : Code}
  {ls pre post other rest : List Line} {l r : Line} {last row : Nat} {loc origin : Option Nat}

private theorem nextStart (l : Line) (pre : List Line) :
    start (l::pre) = start pre + (record l).length := by
  simp [start,Store.records]; omega

private theorem index (order : Ordered ls) (a : ls = pre ++ l::post)
    (b : ls = other ++ r::rest) :
    start pre + (record l).length = start other + (record r).length ↔ l.number = r.number := by
  subst ls
  induction pre generalizing other with
  | nil =>
    cases other with
    | nil => cases b; simp
    | cons h hs =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at b
      obtain ⟨rfl,rfl⟩ := b
      have lt := (List.pairwise_cons.mp order).1 r (by simp)
      rw [nextStart,Store.record_length r]
      have low : 1024 ≤ start hs := Nat.le_add_right _ _
      rw [show start [] = 1024 from rfl]
      omega
  | cons h hs ih =>
    rw [List.cons_append] at order b
    cases other with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at b
      obtain ⟨rfl,rfl⟩ := b
      have lt := (List.pairwise_cons.mp order).1 l (by simp)
      rw [nextStart,Store.record_length l]
      have low : 1024 ≤ start hs := Nat.le_add_right _ _
      rw [show start [] = 1024 from rfl]
      omega
    | cons h' hs' =>
      rw [List.cons_append,List.cons.injEq] at b
      obtain ⟨rfl,b⟩ := b
      have eq := ih (List.pairwise_cons.mp order).2 b
      rw [nextStart,nextStart]
      omega

/-- Two cursors in the same direct command ultimately reach the same
terminator, even when either is already at a suffix. -/
private theorem direct (a : Buffer stop xs m) (b : Buffer last ys m)
    (lo : 61440 ≤ stop) (hi : 61440 ≤ last) : stop = last := by
  obtain ⟨cs,ok,eq,mem⟩ := a.direct lo a.hi
  obtain ⟨ds,ok',eq',mem'⟩ := b.direct hi b.hi
  rw [← eq,← eq',unique ok ok' mem mem']

private theorem sameLine (h : Active s loc m)
    (place : Place s.work m stop loc post) (saved : Origin s.work.lines last origin rest row)
    (a : Buffer stop xs m) (b : Buffer last ys m) :
    stop = last ↔ loc = origin := by
  cases place with
  | direct lo =>
    cases saved with
    | direct hi => exact iff_of_true (direct a b lo hi) rfl
    | stored split endPtr =>
      obtain ⟨_,_,_,bound,_⟩ := h.recordAt split
      exact iff_of_false (by omega) (by simp)
  | stored split _ endPtr =>
    cases saved with
    | direct hi =>
      obtain ⟨_,_,_,bound,_⟩ := h.recordAt split
      exact iff_of_false (by omega) (by simp)
    | stored cut lastPtr =>
      have eq := index h.valid.order split cut
      rw [endPtr,lastPtr,Nat.add_right_cancel_iff] at eq
      simpa only [Option.some.injEq] using eq

/-- NEXT uses an address comparison. The specification tests the
line number and the exact remaining tokens, including the variable. -/
theorem samePosition (h : Active s loc m)
    (place : Place s.work m stop loc post) (saved : Origin s.work.lines last origin rest row)
    (a : Buffer stop xs m) (b : Buffer last ys m) :
    address stop xs = address last ys ↔ loc = origin ∧ xs = ys := by
  have key := sameLine h place saved a b
  constructor
  · intro eq
    have mem := a.bytes
    rw [eq] at mem
    have code := unique a.ok b.ok mem b.bytes
    refine ⟨key.mp ?_,code⟩
    rw [← a.endAt,← b.endAt,eq,code]
  rintro ⟨line,rfl⟩
  rw [key.mpr line]

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
