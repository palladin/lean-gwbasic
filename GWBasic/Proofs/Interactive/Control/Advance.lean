import GWBasic.Proofs.Interactive.Control.Separators
import GWBasic.Proofs.Interactive.Control.End

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Spec.Parser (skipSeparators)

/-- What the machine sees at the end of a parsed statement and
what the parser returns as input to the next statement. -/
inductive Boundary : Code → Code → Prop
  | eol : Boundary [] []
  | comment {xs} : Boundary (.char '\'' :: xs) (.char '\'' :: xs)
  | colon {xs} : Boundary (.char ':' :: xs) (skipSeparators xs)

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas stop : Nat}
  {xs rest : Code} {ls : List Spec.Line}

theorem clean (xs : Code) : spaces (skipSeparators xs) = skipSeparators xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [skipSeparators, List.dropWhile_cons]
    split
    · exact ih
    · rename_i h
      rw [spaces, List.dropWhile_cons, ite_eq_right (by simp at h; simp [h.1])]

private theorem separated (h : Active s loc m) (place : Place s.work m stop loc ls)
    (source : Reach rest) (cur : Cursor stop rest m)
    (free : spaces rest = rest) (enough : 40000 ≤ gas) :
    Sim (Spec.advance .terminal s ⟨loc, rest, ls⟩) (exec gas (donePC false (head rest)) m) := by
  rw [donePC]
  simp only [Bool.false_eq_true, false_and, or_false, ite_false, head_zero cur.ok]
  cases rest with
  | nil =>
    rw [ite_eq_left rfl]
    exact endLine h place cur.toBuffer cur.ptr enough
  | cons x xs =>
    rw [ite_eq_right (by simp)]
    have point : Point s ⟨loc, x :: xs, ls⟩ stop m := by
      refine ⟨⟨h, place, source⟩, ?_⟩
      change Cursor stop (spaces (x :: xs)) m
      rwa [free]
    exact nextStatement point (by omega)

theorem afterStatement (h : Active s loc m) (place : Place s.work m stop loc ls)
    (source : Reach rest) (cur : Cursor stop xs m) (edge : Boundary xs rest)
    (enough : 66000 ≤ gas) :
    Sim (Spec.advance .terminal s ⟨loc, rest, ls⟩) (exec gas pc%L.afterStatement m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 6
  let a := compared m .X1 0
  let b := compared a .X1 39
  let c := compared b .X1 58
  cases edge with
  | eol =>
    have zero : a.equal = true := beq_iff_eq.mpr cur.val
    rw [more (step%L.afterStatement _), more (step%L.afterStatement_4 _), ite_eq_left zero]
    exact endLine (h.cmp _ _) (place.keep rfl rfl) (cur.toBuffer.keep rfl) cur.ptr (by omega)
  | comment =>
    have nz : a.equal = false := by change (m.get .X1 == 0) = _; rw [cur.val]; rfl
    have eq : b.equal = true := beq_iff_eq.mpr cur.val
    rw [more (step%L.afterStatement _), more (step%L.afterStatement_4 _), nz, ite_eq_right (by decide), more (step%L.afterStatement_8 _),
      more (step%L.afterStatement_12 _), ite_eq_left eq]
    have fr : Frame m b [] := Frame.refl.cmp.cmp
    exact nextStatement (p := ⟨loc, _, ls⟩) ⟨⟨h.keep fr, place.keep rfl rfl, source⟩, cur.keep fr⟩ (by omega)
  | @colon tail =>
    have nz : a.equal = false := by change (m.get .X1 == 0) = _; rw [cur.val]; rfl
    have ne : b.equal = false := by change (m.get .X1 == 39) = _; rw [cur.val]; rfl
    have eq : c.equal = true := beq_iff_eq.mpr cur.val
    rw [more (step%L.afterStatement _), more (step%L.afterStatement_4 _), nz, ite_eq_right (by decide), more (step%L.afterStatement_8 _),
      more (step%L.afterStatement_12 _), ne, ite_eq_right (by decide), more (step%L.afterStatement_16 _), more (step%L.afterStatement_20 _),
      eq, ite_eq_right (by decide)]
    have fr : Frame m c [] := Frame.refl.cmp.cmp.cmp
    have size' : size (.char ':' :: tail) = 1 + size tail := size_cons _ _
    have bound := cur.bound
    have len := leading_size cur.ok.tail
    obtain ⟨g, rfl⟩ : ∃ g, k = g+4+leading (packed tail)*6+1 :=
      ⟨k-(5+leading (packed tail)*6), by omega⟩
    obtain ⟨u, skip, keep, cur'⟩ := (skipOne false).run (cur.keep fr) rfl g
    obtain ⟨v, t, lo, run, fr', next⟩ := separators false cur' (space_free _)
      (by omega : 40000+6+11*size (spaces tail) ≤ g)
    rw [space_skip] at run next
    have saved := ((fr.weaken (by decide)).trans keep).trans fr'
    have seq : exec (g+4+leading (packed tail)*6+1) pc%L.skipSeparator c =
        exec v (donePC false (head (skipSeparators tail))) t := skip.trans run
    rw [seq]
    exact separated (h.keep saved) (place.keep (saved.reg _ (by decide)) rfl) source next (clean tail) lo

end GWBasic.Proofs.Interactive.Entry.Flow
