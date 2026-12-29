import GWBasic.Proofs.Interactive.Print.Number
import GWBasic.Proofs.Interactive.Print.Render

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Expression (reserve)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n : Nat} {xs : Code}

private def numeric (s : Spec.State) (p : Spec.Cursor) (tail : Code) (n : Nat) :
    Expression.Finish := fun col v rest =>
  let (text,next) := Spec.place col v.text
  Spec.emit text (items s p tail next false (Spec.Parser.printItems.loop n rest))

private theorem numeric_spec (s : Spec.State) (p : Spec.Cursor) (n : Nat) (suppress : Bool)
    (ne : (splitArgs xs).1 ≠ []) (semi : ¬begins (.char ';') (splitArgs xs).1)
    (comma : ¬begins (.char ',') (splitArgs xs).1) (quote : ¬begins (.char '"') (splitArgs xs).1) :
    render s p xs (n+1) suppress =
      Expression.present s p (Expression.full s.work.vars (splitArgs xs).1)
        (numeric s p (splitArgs xs).2 n) := by
  rw [render, Spec.Parser.printItems.loop.eq_6 _ _ ne (fun _ eq => semi ⟨_,eq⟩)
    (fun _ eq => comma ⟨_,eq⟩) (fun _ eq => quote ⟨_,eq⟩), Expression.full]
  cases Spec.Parser.expression (splitArgs xs).1 with
  | error => rfl
  | ok pair =>
    obtain ⟨e,rest⟩ := pair
    dsimp only [items, Expression.present, Expression.read]
    rw [Spec.printItems.render, Expression.deliver_bind]
    congr 1
    funext col out
    cases out with
    | error => rfl
    | ok v =>
      dsimp only
      split <;> rfl

verify_pc L.item_24

theorem numberItem (ops : Expression.Operators) (ih : Loop n) (suppress : Bool) (h : Status s p stop m)
    (cur : Cursor stop xs m) (shape : Reach xs) (free : spaces xs = xs)
    (ne : (splitArgs xs).1 ≠ []) (semi : head xs ≠ 59)
    (comma : head xs ≠ 44) (quote : head xs ≠ 34)
    (length : (splitArgs xs).1.length ≤ n+1) (lo : budget p xs ≤ gas+13) :
    Sim (render s p xs (n+1) suppress) (exec gas pc%L.item_24 m) := by
  have other (b : UInt8) (l : 32 ≤ b.toNat) (u : b.toNat ≤ 126) (c : b ≠ 58) (a : b ≠ 39)
      (no : head xs ≠ b) : ¬begins (.char (Char.ofNat b.toNat)) (splitArgs xs).1 :=
    mt (split_begins cur.ok l u c a).mpr no
  rw [numeric_spec _ _ _ _ ne (other 59 (by decide) (by decide) (by decide) (by decide) semi)
    (other 44 (by decide) (by decide) (by decide) (by decide) comma)
    (other 34 (by decide) (by decide) (by decide) (by decide) quote)]
  unfold budget at lo
  obtain ⟨i, rfl⟩ := splitGas gas 1
  rw [more (step%L.item_24 _)]
  apply Expression.atom ops (budget := reserve p + 1900 + 2880*weight xs) h cur shape free pc%L.item_28
    (by omega) (by unfold Expression.cost; omega)
  intro col g ys v t used status next source clean held _ fuel
  have left : budget p ys + 2883 ≤ g := by
    have := used.weight
    unfold Expression.cost at fuel
    unfold budget
    omega
  obtain ⟨j, rfl⟩ := splitGas g 2883
  obtain ⟨k,a,spare,run,ctx,after⟩ := number status next held j
  rw [run, numeric, ← used.rest]
  exact Match.output _ (ih false ctx after source clean (by have := used.shorter; omega) (by omega))

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
