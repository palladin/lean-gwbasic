import GWBasic.Proofs.Interactive.Control.SubDecode

namespace GWBasic.Proofs.Interactive.Entry.Flow.Subroutine

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token)
open Lexical (stepMode)
open Spec.Parser (returnPoint)

variable {m : CPU.State} {gas stop budget : Nat} {xs : Code} {x : Token}

private def resume : ContextMode → Code → Code
  | .code => returnPoint false false
  | .quoted => returnPoint false true
  | .fields => returnPoint true false
  | .fieldString => returnPoint true true
  | .remark => fun _ => []

private theorem empty (q : ContextMode) : resume q [] = [] := by cases q <;> rfl

private theorem transition {q : ContextMode} (ok : Store.CodeOK (x :: xs))
    (shape : Shape q (x :: xs)) (bound : weight (x :: xs) ≤ capacity) :
    (nextPC q (head (x :: xs)) = pc%L.saveSub ∧
      Boundary (x :: xs) (resume q (x :: xs)) ∧ Reach (resume q (x :: xs))) ∨
    (nextPC q (head (x :: xs)) = skipPC (stepMode q x) ∧
      resume q (x :: xs) = resume (stepMode q x) xs) := by
  have nz := (Store.tag_ok ok).1
  have col : Store.tag x = 58 ↔ x = .char ':' := tag_char ok (by decide : 32 ≤ (58 : UInt8).toNat) (by decide)
  have apo : Store.tag x = 39 ↔ x = .char '\'' := tag_char ok (by decide : 32 ≤ (39 : UInt8).toNat) (by decide)
  have quo : Store.tag x = 34 ↔ x = .char '"' := tag_char ok (by decide : 32 ≤ (34 : UInt8).toNat) (by decide)
  have rem : Store.tag x = 143 ↔ x = .keyword .rem := tag_keyword (k := .rem) ok
  have dat : Store.tag x = 132 ↔ x = .keyword .data := tag_keyword (k := .data) ok
  have wt : weight xs ≤ capacity := Nat.le_trans (weight_le (List.suffix_cons _ _)) bound
  rw [head_cons,nextPC.eq_def,ite_eq_right nz]
  cases q with
  | code =>
    simp only [col,apo,quo,rem,dat]
    by_cases c : x = .char ':'
    · subst x
      exact .inl ⟨rfl,.colon,(Reach.mk shape.step wt).separators⟩
    by_cases a : x = .char '\''
    · subst x
      exact .inl ⟨rfl,.comment,⟨shape,bound⟩⟩
    right
    by_cases b : x = .char '"'
    · subst x; exact ⟨rfl,rfl⟩
    by_cases r : x = .keyword .rem
    · subst x; exact ⟨rfl,rfl⟩
    by_cases d : x = .keyword .data
    · subst x; exact ⟨rfl,rfl⟩
    simp [resume,returnPoint,stepMode,c,a,b,r,d]
  | remark => exact .inr ⟨rfl,rfl⟩
  | fields =>
    obtain ⟨c,rfl⟩ := shape.literal (by decide)
    by_cases a : c = ':'
    · subst c; exact .inl ⟨rfl,.colon,(Reach.mk shape.step wt).separators⟩
    right
    by_cases b : c = '"'
    · subst c; exact ⟨rfl,rfl⟩
    simp [resume,returnPoint,stepMode,col,quo,a,b]
  | quoted | fieldString =>
    obtain ⟨c,rfl⟩ := shape.literal (by decide)
    right
    by_cases b : c = '"'
    · subst c; exact ⟨rfl,rfl⟩
    simp [resume,returnPoint,stepMode,quo,b]

private theorem scan (q : ContextMode) (cur : Cursor stop xs m)
    (shape : Shape q xs) (bound : weight xs ≤ capacity)
    (lo : budget+13+26*xs.length ≤ gas) :
    ∃ g t ys, budget ≤ g ∧ exec gas (scanPC q) m = exec g pc%L.saveSub t ∧
      Frame m t [.X30,.X4,.X27,.X1] ∧ Cursor stop ys t ∧ Boundary ys (resume q xs) ∧ Reach (resume q xs) := by
  induction xs generalizing q m gas with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 13
    obtain ⟨g,t,left,run,fr,next⟩ := decode q cur k
    rw [empty,run,nextPC.eq_def,ite_eq_left (show head [] = 0 by rfl)]
    exact ⟨g,t,[],by omega,rfl,fr.weaken (by decide),next,.eol,⟨trivial,by decide⟩⟩
  | cons x xs ih =>
    rw [List.length_cons] at lo
    obtain ⟨k,rfl⟩ := splitGas gas 13
    obtain ⟨j,u,left,step,fr,next⟩ := decode q cur k
    rw [step]
    rcases transition cur.ok shape bound with ⟨pc,edge,src⟩ | ⟨pc,rest⟩
    · rw [pc]
      exact ⟨j,u,_,by omega,rfl,fr.weaken (by decide),next,edge,src⟩
    rw [pc,rest]
    obtain ⟨l,rfl⟩ := splitGas j 13
    obtain ⟨g,t,fuel,run,keep,after⟩ := skip (stepMode q x) next l
    have wt := Nat.le_trans (weight_le (List.suffix_cons x xs)) bound
    obtain ⟨v,a,ys,spare,done,saved,last,edge,src⟩ :=
      ih _ after shape.step wt (gas := g) (by omega)
    exact ⟨v,a,ys,spare,run.trans done,((fr.weaken (by decide)).trans keep).trans saved,last,edge,src⟩

theorem suffix (cur : Cursor stop xs m) (src : Reach xs) (lo : budget+6700 ≤ gas) :
    ∃ g t ys, budget ≤ g ∧ exec gas pc%L.subSuffix m = exec g pc%L.saveSub t ∧
      Frame m t [.X30,.X4,.X27,.X1] ∧ Cursor stop ys t ∧
      Boundary ys (returnPoint false false xs) ∧ Reach (returnPoint false false xs) := by
  have len : xs.length ≤ 255 := Nat.le_trans (length_le_weight _) src.bound
  exact scan (budget := budget) (gas := gas) .code cur src.shape src.bound (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Subroutine
