import GWBasic.Proofs.Text.Statement.Chain
import GWBasic.Proofs.Interactive.Control.Split

/-! A byte above the source alphabet can only be produced by the
word scanner. The following input starts at a whole scanner chunk. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text CodeOK)
open Interactive.Entry.Flow (splitArgs split_cons split_spaces head packed)
open Spec (Code Token wordChar identifier spaces)
open Spec.Tokenizer
open Statement (Fragment normalized spelling separated)
open Record (unpack pack unit)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

private theorem past {zs : Code} (ok : CodeOK xs) (pre : Code)
    (eq : xs ++ ys = pre ++ Token.char c :: zs) (large : 126 < c.toNat) :
    ∃ ds, ys = ds ++ Token.char c :: zs := by
  induction xs generalizing pre with
  | nil => exact ⟨_,eq⟩
  | cons t xs ih =>
    cases pre with
    | nil =>
      have tag : t = .char c := (List.cons.inj eq).1
      exact False.elim (Nat.not_lt_of_ge (ok c (by simp [tag])).2 large)
    | cons a pre => exact ih ok.tail pre (List.cons.inj eq).2

theorem following (legal : Text cs) (pre : Code)
    (eq : Record.pack k target cs = pre ++ Token.char c :: xs) (large : 126 < c.toNat) :
    Aligned xs := by
  induction k generalizing target cs pre with
  | zero => cases pre <;> contradiction
  | succ k ih =>
    cases cs with
    | nil => cases pre <;> contradiction
    | cons d cs =>
      obtain ⟨ok,tail⟩ := Interactive.Entry.Store.chunk_ok legal target
      rw [Record.pack] at eq
      dsimp only [unit] at eq
      split at eq
      · obtain ⟨ds,h⟩ := past ok pre eq large
        exact ih tail ds h
      · cases pre with
        | nil => exact ⟨_,_,_,tail,(List.cons.inj eq).2.symm⟩
        | cons a pre => exact ih tail pre (List.cons.inj eq).2

theorem afterMarker {r : Fragment} (start : normalized r = .char c :: xs)
    (large : 126 < c.toNat) : Aligned xs := by
  have suf := (show List.IsSuffix (normalized r) r.encoded.body from List.dropWhile_suffix _).trans r.suffix
  rw [start] at suf
  obtain ⟨pre,eq⟩ := suf
  refine following (cs := Interactive.Entry.Reader.chars r.origin.text)
    (k := r.origin.text.length) (target := false) ?_ pre eq.symm large
  intro d hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact r.origin.legal.printable b hb

end GWBasic.Proofs.Text.Screen
