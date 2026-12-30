import GWBasic.Proofs.Text.Frames.Plain
import GWBasic.Proofs.Text.Control.ReadCall
import GWBasic.Proofs.Text.Statement.DataBoundary

/-! Keep enough lexer information to recognize the first delimiter, even if a line number stopped inside a tokenized chunk. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Interactive
open Interactive.Entry.Store (Text)
open Interactive.Entry.Flow (Shape ContextMode)
open Spec (Code Token wordChar)
open Spec.Tokenizer
open Screen (Aligned)
open Record (unpack)

variable {xs ys zs : Code} {x : Token} {c : Char} {cs : List Char} {q : ContextMode}

inductive Loose : Code → Prop
  | start {xs : Code} (h : Aligned xs) : Loose xs
  | cons {t : Token} {xs : Code} (plain : Plain.Interior t) (after : Loose xs) : Loose (t::xs)

theorem Loose.before (all : ∀ t ∈ xs, Plain.Interior t) (tail : Aligned ys) : Loose (xs++ys) := by
  induction xs with
  | nil => exact .start tail
  | cons t xs ih => exact .cons (all t (by simp)) (ih (fun u m => all u (by simp [m])))

theorem Loose.tail (h : Loose (x::xs)) (safe : Plain x) : Loose xs := by
  cases h with
  | cons _ after => exact after
  | start h =>
    obtain ⟨k,target,cs,ok,eq⟩ := h
    cases k with
    | zero => contradiction
    | succ k =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        have tail := (Interactive.Entry.Store.chunk_ok ok target).2
        have plain := Plain.piece target c cs
        have shape := Screen.Piece.scan target c cs
        rw [Record.pack] at eq
        generalize chunk target c cs = z at tail plain shape eq
        obtain ⟨ts,ds,flag⟩ := z
        dsimp only at tail plain shape eq
        generalize nextMode target c ts ds Spec.textKeywords = mode at eq
        generalize Record.unit c ts = part at plain shape eq
        cases part with
        | nil => cases shape
        | cons t ts =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          exact .before (plain safe) ⟨_,_,_,tail,rfl⟩

theorem Loose.special (h : Loose (x::xs)) (test : ¬Plain x) : Aligned (x::xs) := by
  cases h with
  | start a => exact a
  | cons p _ => exact False.elim (test p.1)

theorem Loose.comma (h : Loose (.char ','::xs)) : Aligned (.char ','::xs) := by
  cases h with
  | start a => exact a
  | cons p _ => exact False.elim (p.2 rfl)

theorem alignedShape (h : Aligned xs) : Shape .code (unpack xs) := by
  obtain ⟨k,target,ds,ok,rfl⟩ := h
  rw [Record.pack_inverse _ _ ok]
  exact (Interactive.Entry.Flow.Lexical.loop _ _ _ Spec.textKeywords).shape

open Spec.Parser (returnPoint)

theorem crossed (h : Reference.Skipped xs ys) (start : Loose xs) :
    Loose ys ∧ returnPoint false false (unpack xs) = returnPoint false false (unpack ys) := by
  induction h with
  | refl => exact ⟨start,rfl⟩
  | @step xs ys a ok _ ih =>
    have plain : Plain (.char a) := by
      rcases ok with rfl | d
      · unfold Plain;decide
      · refine ⟨?_,?_,?_,nofun,nofun⟩ <;> intro eq <;> cases eq <;> revert d <;> decide
    obtain ⟨next,eq⟩ := ih (start.tail plain)
    have small : a.toNat ≤ 126 := by rcases ok with rfl | d <;> first | decide | omega
    change Loose ys ∧ returnPoint _ _ (Record.expandByte a ++ unpack xs) = _
    rw [Record.expandByte,ite_eq_left small,List.singleton_append]
    obtain ⟨col,apo,qt,rem,dat⟩ := plain
    exact ⟨next,by simp [returnPoint,col,apo,qt,eq]⟩

end GWBasic.Proofs.Text.Control.Stack
