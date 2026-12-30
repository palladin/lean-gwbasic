import GWBasic.Proofs.Interactive.Lexical.Read

namespace GWBasic.Proofs.Interactive.Entry.Flow

open Spec (Code Token Keyword spaces wordChar)
open Spec.Tokenizer

namespace Lexical

variable {x : Token} {xs ys ts : Code} {mode : ContextMode} {c : Char} {cs ds : List Char}

private theorem digitsShape (n : Nat) (h : Shape .code xs) :
    Shape .code ((toString n).toList.map Token.char ++ xs) := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits]
  suffices ∀ fuel n cs, Shape .code (List.map Token.char cs ++ xs) →
      Shape .code ((Nat.toDigitsCore 10 fuel n cs).map Token.char ++ xs) from this _ _ [] h
  intro fuel
  induction fuel with
  | zero => intro n cs h; exact h
  | succ k ih =>
    intro n cs rest
    have d : ∀ b : Fin 10, b.val.digitChar.isLower = false ∧ b.val.digitChar ≠ '"' ∧
        b.val.digitChar ≠ '\'' := by decide +kernel
    obtain ⟨low,q,a⟩ := d ⟨n % 10, Nat.mod_lt _ (by decide)⟩
    have ok := regular low q a rest
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · exact ok
    · exact ih _ _ ok

private theorem packed (p : Spec.MBF.Precision) (x : Spec.MBF.Magnitude) (h : Shape .code xs) :
    Shape .code (.numeric (Spec.MBF.pack p false x) :: xs) := by
  cases p <;> exact ⟨rfl, h⟩

private theorem real (p : Spec.MBF.Precision) (n : Nat) (power : Int) (h : Shape .code xs) :
    Shape .code (.numeric (Spec.MBF.decimal p n power).1 :: xs) := by
  dsimp only [Spec.MBF.decimal, Spec.MBF.largest]
  repeat' first | exact packed _ _ h | split

private theorem number {target : Bool} (cont : Resume (decimal target cs).2.1 xs) :
    Shape .code ((decimal target cs).1 ++ xs) := by
  have rest := cont.shape
  simp only [decimal, Id.run, pure, Pure.pure] at rest ⊢
  generalize digits cs = z at *
  obtain ⟨ds, ys⟩ := z
  dsimp only at rest ⊢
  split
  · exact digitsShape _ rest
  split
  · rename_i test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    refine ⟨⟨rfl, ?_⟩, rest⟩
    have small := test.2
    have ok (n : Nat) (lt : n < 32768) : n.toInt16.toUInt16.toNat < 32768 := by
      change n % 65536 < 32768
      omega
    exact ok _ small
  · exact real _ _ _ rest

private theorem chunkShape {target : Bool} (cont : Resume (chunk target c cs).2.1 xs) :
    Shape .code ((chunk target c cs).1 ++ xs) := by
  dsimp only [chunk] at cont ⊢
  split
  · rename_i test
    rw [ite_eq_left test] at cont
    exact number cont
  · rename_i test
    rw [ite_eq_right test] at cont
    exact read cont

theorem loop (fuel : Nat) (target : Bool) (cs : List Char) (reserved : List String := []) :
    Resume cs (scanLine.loop reserved fuel target cs).1 := by
  induction fuel generalizing cs target with
  | zero => exact ⟨Shape.empty, fun _ => rfl, fun _ _ => .inl rfl⟩
  | succ fuel ih =>
    cases cs with
    | nil => exact ⟨Shape.empty, fun _ => rfl, by simp⟩
    | cons c cs =>
      let part := chunk target c cs
      have rest := ih (nextMode target c part.1 part.2.1 reserved) part.2.1
      refine ⟨chunkShape rest, by simp, ?_⟩
      intro zs eq
      cases eq
      rw [scanLine.loop, show chunk target ':' cs = ([.char ':'], cs, false) by cases target <;> rfl]
      exact .inr ⟨_, rfl⟩

end Lexical

theorem sourceShape {xs} (source : Source xs) : Shape .code xs := by
  obtain ⟨cs, _, rfl⟩ := source
  exact (Lexical.loop _ _ _).shape

end GWBasic.Proofs.Interactive.Entry.Flow
