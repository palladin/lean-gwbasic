import GWBasic.Proofs.Text.Statement.Boundary

/-! A colon in a quoted DATA field is text. The first unquoted colon starts
a new chunk, so later code can safely read ordinary identifiers. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text)
open Spec (Token Code Keyword)
open Spec.Tokenizer
open Spec.Parser (skipSeparators)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

def Fields (q : Bool) : Code → Prop
  | .char c :: xs =>
    if q = false ∧ c = ':' then Aligned (.char c :: xs)
    else Fields (if c = '"' then !q else q) xs
  | _ => True

theorem fields (q : Bool) (cs : List Char) (k : Nat) (target : Bool)
    (tail : Text (dataFields q cs).2) :
    Fields q (((dataFields q cs).1.map Token.char) ++ Record.pack k target (dataFields q cs).2) := by
  induction cs generalizing q with
  | nil => cases k <;> exact trivial
  | cons c cs ih =>
    rw [dataFields] at tail ⊢
    split at tail
    · rename_i h
      rw [ite_eq_left h]
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
      obtain ⟨rfl,rfl⟩ := h
      cases k with
      | zero => exact trivial
      | succ k =>
        change Fields false (Record.pack (k+1) target (':'::cs))
        have eq : Record.pack (k+1) target (':'::cs) =
            .char ':' :: Record.pack k false cs := by
          rw [Record.pack]
          simp only [chunk,show ':'.isDigit = false by rfl,show (':' == '.') = false by rfl,
            Bool.and_false,Bool.false_and,Bool.or_self,Bool.false_eq_true,↓reduceIte]
          rfl
        rw [eq,Fields,ite_eq_left (And.intro rfl rfl)]
        exact ⟨_,_,_,tail,eq.symm⟩
    · rename_i h
      rw [ite_eq_right h]
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
      have ne : ¬(q = false ∧ c = ':') := fun yes => h yes.symm
      simp only [List.map_cons,List.cons_append]
      rw [Fields,ite_eq_right ne]
      simpa only [beq_iff_eq] using ih (if c == '"' then !q else q) tail

theorem dataStart (start : Begins (.keyword .data :: xs)) : Fields false xs := by
  rcases start with ⟨k,target,cs,ok,eq⟩|⟨ys,bad⟩
  · cases k with
    | zero => contradiction
    | succ k =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        have tail := (Interactive.Entry.Store.chunk_ok ok target).2
        have shape := Piece.scan target c cs
        rw [Record.pack] at eq
        generalize chunk target c cs = z at shape tail eq
        obtain ⟨ts,ds,flag⟩ := z
        dsimp only at shape tail eq
        generalize nextMode target c ts ds Spec.textKeywords = mode at eq
        generalize Record.unit c ts = piece at shape eq
        cases shape with
        | plain _ _ bad => exact False.elim (bad (List.cons.inj eq).1.symm)
        | one | otherwise => cases eq
        | fields ds =>
          rw [(List.cons.inj eq).2]
          exact fields false ds k mode tail
  · cases bad

end GWBasic.Proofs.Text.Screen
