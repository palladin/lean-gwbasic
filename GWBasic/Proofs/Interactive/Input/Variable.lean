import GWBasic.Proofs.Interactive.Expression.Scalar

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Expression
open Expression.Scalar (letter parsedName)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys : Code}

/-- Every variable consumed by the scanner occupies at least one token.
The unread suffix still points into the same statement. -/
theorem variableCall (cur : Cursor stop xs m) (src : Reach xs) (valid : letter (head xs))
    (pc : Int64) (lo : budget+6*size xs+24 ≤ gas) :
    ∃ g t ys name, budget + 6*size ys ≤ g ∧
      exec gas pc%L.scalar (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Frame m t (.X30 :: Scalar.regs) ∧ Cursor stop ys t ∧
      Spec.variable? (splitArgs xs).1 = some (name,(splitArgs ys).1) ∧
      Consumed xs ys ∧ Reach ys := by
  have eq := valid
  unfold letter at eq
  obtain ⟨tail,e⟩ := (head_char (b := head xs) cur.ok (by omega) (by omega)).mp rfl
  generalize head xs = b at valid e
  subst xs
  have name : 65 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat < 91 := by
    rw [Reader.char_code]; exact valid
  rw [size_cons,show (tokenBytes (.char (Char.ofNat b.toNat))).length = 1 from rfl] at lo
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+6*size tail+24 := ⟨gas-(6*size tail+24),by omega⟩
  obtain ⟨g,t,ys,kind,i,left,run,fr,next,sp,_⟩ := Scalar.call cur src name pc k
  exact ⟨g,t,ys,_,by omega,run,fr,next,parsedName src name sp,sp.used,sp.shape⟩

theorem afterComma (cur : Cursor stop (.char ',' :: xs) m) (pc : Int64)
    (lo : budget+6*size (.char ',' :: xs)+6 ≤ gas) :
    ∃ g t, budget+6*size (spaces xs) ≤ g ∧
      exec gas pc%L.nextChar (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Frame m t nextRegs ∧ Cursor stop (spaces xs) t := by
  have cost := leading_size cur.ok.tail
  rw [size_cons,show (tokenBytes (.char ',')).length = 1 from rfl] at lo
  obtain ⟨g,rfl⟩ : ∃ g, gas = g+5+leading (packed xs)*5+1 :=
    ⟨gas-(6+leading (packed xs)*5),by omega⟩
  obtain ⟨t,run,fr,next⟩ := nextCall cur.toBuffer cur.ptr rfl pc g
  exact ⟨g,t,by omega,run,fr,next⟩

theorem splitChar {c : Char} (xs : Code) (colon : c ≠ ':') (comment : c ≠ '\'') :
    (∃ rest, (splitArgs xs).1 = .char c :: rest) ↔ ∃ tail, xs = .char c :: tail := by
  cases xs with
  | nil => simp [splitArgs,Spec.Parser.splitStatement.split]
  | cons x xs =>
    rw [splitArgs,Spec.Parser.splitStatement.split]
    split
    · rename_i h; simp at h; simp [h,Ne.symm colon]
    split
    · rename_i h; simp at h; simp [h,Ne.symm comment]
    simp

end GWBasic.Proofs.Interactive.Entry.Flow.Input
