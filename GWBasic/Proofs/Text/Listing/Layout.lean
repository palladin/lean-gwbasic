import GWBasic.Proofs.Text.Listing.Spelling
import GWBasic.Proofs.Text.Unpack

/-! Recover the display text from a packed record. The extra space
following a word is observable only when the line is listed. -/

namespace GWBasic.Proofs.Text.Listing

open Interactive
open Interactive.Entry.Store (CodeOK Text Printable)
open Spec (Code Token)
open Spec.Tokenizer
open Record (expandByte)

def put (t : Token) (tail : Code) : Code :=
  match t with
  | .char c =>
    if c.toNat ≤ 126 then t :: tail else
    let word := expandByte c
    if tail.head?.any (separate (Spec.expand word)) then word ++ .char ' ' :: tail else word ++ tail
  | _ => t :: tail

def layout (ts : Code) : Code := ts.foldr put []

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool}

theorem plain_head (ok : CodeOK xs) (ys : Code) : layout (xs ++ ys) = xs ++ layout ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change put t (layout (xs ++ ys)) = t :: (xs ++ layout ys)
    rw [ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))]
    cases t with
    | char d => simp [put,(ok d (by simp)).2]
    | _ => rfl

theorem unit (legal : Text (c :: cs)) (target : Bool) (ys : Code) :
    let ts := (chunk target c cs).1
    layout (Record.unit c ts ++ ys) =
      if c.isAlpha && Spec.textKeywords.contains (Spec.expand ts) &&
          (layout ys).head?.any (separate (Spec.expand ts)) then ts ++ .char ' ' :: layout ys
      else ts ++ layout ys := by
  have ⟨ok,_⟩ := Interactive.Entry.Store.chunk_ok legal target
  dsimp only
  unfold Record.unit
  by_cases alpha : c.isAlpha
  · have good := legal c (by simp)
    rw [alpha_chunk c good.1 good.2 alpha,ite_eq_left alpha]
    cases eq : wordByte (chunk target c cs).1 with
    | none => simpa [alpha] using plain_head ok ys
    | some b =>
      have high := (Record.marker eq).1
      have word := (Record.marker_expands eq).trans (Record.chunk_mark good alpha eq).1
      simp only [alpha,Option.isSome_some,Bool.and_self,Bool.true_and,List.singleton_append]
      change put (.char (Char.ofNat b.toNat)) (layout ys) = _
      rw [put,ite_eq_right (by rw [Interactive.Entry.Reader.char_code];omega),word]
  · simp [alpha,plain_head ok ys]

theorem restore (fuel : Nat) (target : Bool) (ok : Text cs) :
    layout (Record.pack fuel target cs) = listingCode Spec.textKeywords fuel target cs := by
  induction fuel generalizing cs target with
  | zero => rfl
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [Record.pack,listingCode]
      dsimp only
      rw [unit ok]
      rw [ih _ (Interactive.Entry.Store.chunk_ok ok target).2]

theorem text (r : Row) :
    r.source.text = (toString r.number ++ " ") ++ Spec.expand (layout r.encoded.body) := by
  have ok : Text (Interactive.Entry.Reader.chars r.text) := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    rw [Printable,Interactive.Entry.Reader.char_code]
    exact r.legal.printable b hb
  rw [Row.encoded]
  dsimp only
  rw [restore _ _ ok]
  simp [Spec.Line.text,Row.source,String.append_assoc];rfl

end GWBasic.Proofs.Text.Listing
