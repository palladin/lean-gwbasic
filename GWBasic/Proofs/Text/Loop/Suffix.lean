import GWBasic.Proofs.Text.Loop.Encoding

/-! Every token expands to at least one source token. Equal source suffixes of a single record start at the same packed byte. -/

namespace GWBasic.Proofs.Text.Loop

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed head size head_cons)
open Entry.Store.Extended (CodeOK tag tag_ok)
open Record (unpack)
open Spec (Code Token)
variable {xs ys zs : Code} {x y : Token} {s : CPU.State} {i : Nat}

private theorem shorter (ok : CodeOK (x::xs)) : (unpack xs).length < (unpack (x::xs)).length := by
  obtain ⟨a,as,h,_⟩ := Statement.expanded_head ok
  change _ < (Record.unpackToken x ++ unpack xs).length
  rw [h,List.length_append,List.length_cons]
  omega

private theorem proper (ok : CodeOK (x::ys++xs)) : unpack (x::ys++xs) ≠ unpack xs := by
  rw [List.cons_append] at *
  have lt := shorter ok
  rw [unpack,List.flatMap_append,List.length_append] at lt
  intro eq
  rw [eq,unpack] at lt
  omega

theorem suffix (ok : CodeOK zs) (a : List.IsSuffix xs zs) (b : List.IsSuffix ys zs)
    (same : unpack xs = unpack ys) : xs = ys := by
  obtain ⟨pre,rfl⟩ := a
  obtain ⟨post,eq⟩ := b
  induction pre generalizing post with
  | nil =>
    cases post with
    | nil => exact eq.symm
    | cons h t =>
      rw [←eq] at ok
      rw [List.nil_append] at eq
      rw [←eq] at same
      exact False.elim (proper ok same)
  | cons h t ih =>
    cases post with
    | nil =>
      rw [List.nil_append] at eq
      rw [eq] at same
      exact False.elim (proper ok same.symm)
    | cons =>
      rw [List.cons_append,List.cons_append] at eq
      exact ih ok.tail _ (List.cons.inj eq).2

end GWBasic.Proofs.Text.Loop
