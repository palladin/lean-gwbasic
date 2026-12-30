import GWBasic.Proofs.Text.Expression.Length

/-! A quoted primary is a run of original printable characters.
Without a closing quote the run extends to the end of the record. -/

namespace GWBasic.Proofs.Text.Expression.Literal

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed size)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {closed : Bool} {c : Char}

open Spec.Tokenizer

abbrev quote := Token.char '"'

def ending (closed : Bool) (ys : Code) := if closed then quote :: ys else ys

def text (cs : List Char) (closed : Bool) (ys : Code) :=
  cs.map Token.char ++ ending closed ys

structure Span (cs : List Char) (closed : Bool) (ys : Code) : Prop where
  printable : Text cs
  inside : ∀ c ∈ cs, c ≠ '"'
  final : closed = false → ys = []
  aligned : Aligned ys

theorem Span.tail (h : Span (c::cs) closed ys) : Span cs closed ys :=
  ⟨h.printable.tail,fun d m => h.inside d (by simp [m]),h.final,h.aligned⟩

private theorem beginQuote {k : Nat} {target : Bool} (ok : Text (c::cs))
    (eq : quote :: xs = Record.pack (k+1) target (c::cs)) : c = '"' := by
  have same : unpack (Record.pack (k+1) target (c::cs)) = .char '"' :: unpack xs := by rw [←eq];rfl
  rcases Screen.initial ok same rfl (by decide) with a|b
  · exact a.symm
  have rev : ∀ a : UInt8, '"' = (Char.ofNat a.toNat).toUpper → Char.ofNat a.toNat = '"' := by decide +kernel
  specialize rev c.toNat.toUInt8
  rw [Interactive.Entry.Store.printable_byte (ok c (by simp)),Char.ofNat_toNat] at rev
  exact rev b

private theorem before (cs : List Char) :
    ∀ c ∈ cs.takeWhile (· != '"'), c ≠ '"' := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i h;simpa using And.intro (bne_iff_ne.mp h) ih
    · simp

theorem span (aligned : Aligned (quote :: xs)) :
    ∃ cs closed ys, Span cs closed ys ∧ xs = text cs closed ys := by
  obtain ⟨k,target,cs,ok,start⟩ := aligned
  cases k with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain rfl := beginQuote ok start
      rw [Record.pack] at start
      let code := (quoted cs).1
      let tail := (quoted cs).2
      let mode := nextMode target '"' code tail Spec.textKeywords
      rw [show chunk target '"' cs = (code,tail,false) by cases target <;>rfl] at start
      change quote :: xs = code ++ Record.pack k mode tail at start
      let ds := cs.takeWhile (· != '"')
      let after := cs.drop ds.length
      have chars := ok.tail.take (· != '"')
      have rest : Text tail := (ok.tail.drop ds.length).tail
      have closed : after.isEmpty = true → Record.pack k mode tail = [] := by
        intro h
        have empty : tail = [] := by change after.tail = [];rw [List.isEmpty_iff.mp h];rfl
        rw [empty];cases k <;> rfl
      refine ⟨ds,!after.isEmpty,Record.pack k mode tail,⟨chars,before cs,?_,⟨k,mode,tail,rest,rfl⟩⟩,?_⟩
      · simpa using closed
      · change quote :: xs = (('"' :: ds ++ if after.isEmpty then [] else ['"']).map Token.char ++ _) at start
        simp only [List.map_append,List.map_cons,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at start
        rw [start]
        unfold text ending
        cases after.isEmpty <;> rfl

theorem Span.input (h : Span cs closed ys) (src : Input r (quote :: text cs closed ys)) :
    Input r (spaces ys) := by
  have past : List.IsSuffix ys (quote :: text cs closed ys) := by
    cases closed
    · exact ⟨quote :: cs.map Token.char,rfl⟩
    · exact ⟨quote :: cs.map Token.char ++ [quote],by
        simp [text,ending]⟩
  have shape : Interactive.Entry.Flow.Shape .code (unpack ys) := by
    obtain ⟨k,target,ds,ok,rfl⟩ := h.aligned
    rw [Record.pack_inverse _ _ ok]
    exact (Interactive.Entry.Flow.Lexical.loop _ _ _ Spec.textKeywords).shape
  have tail : Tail r ys := ⟨src.toTail.toTokens.sub past.subset,past.trans src.suffix,shape⟩
  exact ⟨tail.spaced,h.aligned.spaces,Interactive.Entry.Flow.space_free _⟩

end GWBasic.Proofs.Text.Expression.Literal
