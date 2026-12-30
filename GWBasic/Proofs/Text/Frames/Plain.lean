import GWBasic.Proofs.Text.Statement.Chunk

/-! A destination, name or radix literal can span several tokens. Its interior cannot begin a quote, a comment or a new statement. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Interactive
open Interactive.Entry.Store (Text)
open Interactive.Entry.Flow (Shape ContextMode)
open Spec (Code Token wordChar)
open Spec.Tokenizer
open Screen (Aligned)
open Record (unpack)

variable {xs ys zs : Code} {x : Token} {c : Char} {cs : List Char} {q : ContextMode}

def Plain (t : Token) :=
  t ≠ .char ':' ∧ t ≠ .char '\'' ∧ t ≠ .char '"' ∧ t ≠ .keyword .rem ∧ t ≠ .keyword .data

namespace Plain

/-- A comma can separate NEXT counters. It cannot occur inside a name or number. -/
def Interior (t : Token) := Plain t ∧ t ≠ .char ','

theorem letter (h : wordChar c) : Interior (.char c) := by
  refine ⟨⟨?_,?_,?_,nofun,nofun⟩,?_⟩ <;> intro eq <;> cases eq <;> contradiction

theorem digits (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits]
  suffices ∀ fuel n cs, (∀ c ∈ cs, Char.isDigit c) →
      ∀ c ∈ Nat.toDigitsCore 10 fuel n cs, c.isDigit from this _ _ [] (by simp)
  intro fuel
  induction fuel with
  | zero => intro n cs ok;exact ok
  | succ k ih =>
    intro n cs ok
    have digit : ∀ b : Fin 10, b.val.digitChar.isDigit := by decide
    have more : ∀ c ∈ (n%10).digitChar :: cs, c.isDigit := by
      simpa using And.intro (digit ⟨n % 10, Nat.mod_lt _ (by decide)⟩) ok
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · exact more
    · exact ih _ _ more

theorem first {f : Char → Bool} (mem : c ∈ cs.takeWhile f) : f c := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.takeWhile_cons] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | m
      · assumption
      · exact ih m
    · contradiction

theorem based (t : Token) (h : radixDigit t c) : Interior (.char c.toUpper) := by
  have hex : radixDigit .hex c.toUpper = radixDigit .hex c := (Measure.upper c).2.2.1
  have oct : radixDigit .octal c.toUpper = radixDigit .octal c := (Measure.upper c).2.2.2
  have ans : radixDigit .hex c.toUpper ∨ radixDigit .octal c.toUpper := by
    rw [hex,oct]
    unfold radixDigit at h
    split at h
    · exact .inr h
    · exact .inl h
  refine ⟨⟨?_,?_,?_,nofun,nofun⟩,?_⟩ <;> intro eq <;> rw [Token.char.inj eq] at ans <;> revert ans <;> decide

def Chunk : Code → Prop
  | [] => True
  | t::ts => Plain t → ∀ u ∈ ts, Interior u

theorem single (t : Token) : Chunk [t] := by simp [Chunk]

theorem number (target : Bool) (cs : List Char) : Chunk (decimal target cs).1 := by
  dsimp only [decimal,Id.run,pure,Pure.pure]
  generalize Spec.Tokenizer.digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · have all := digits (coefficient ds)
    obtain ⟨d,ts,eq,_⟩ := Screen.Piece.firstDigit (coefficient ds)
    rw [eq] at all ⊢
    rw [List.map_cons,Chunk]
    intro _ t mem
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
    exact letter (by simp [wordChar,all c (by simp [m])])
  split <;> exact single _

theorem name (c : Char) (cs : List Char) : Chunk (word c cs).1 := by
  dsimp only [word]
  generalize Spec.Keyword.read _ = kw
  cases kw with
  | some k =>
    cases k with
    | rem => exact fun p => False.elim (p.2.2.2.1 rfl)
    | data => exact fun p => False.elim (p.2.2.2.2 rfl)
    | otherwise => exact fun p => False.elim (p.1 rfl)
    | _ => exact single _
  | none =>
    dsimp only
    split
    · exact single _
    · simp only [String.toList_ofList,List.map_cons,Chunk]
      intro _ t mem
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨d,word,rfl⟩ := List.mem_map.mp m
      exact letter ((Measure.upper d).2.1.trans (first word))

theorem piece (target : Bool) (c : Char) (cs : List Char) :
    Chunk (Record.unit c (chunk target c cs).1) := by
  unfold Record.unit
  split
  · dsimp only [chunk]
    split
    · exact number _ _
    dsimp only
    unfold Spec.Tokenizer.read
    split
    · exact fun p => False.elim (p.2.1 rfl)
    · exact fun p => False.elim (p.2.2.1 rfl)
    · exact single _
    · intro _ t mem
      obtain ⟨d,m,rfl⟩ := List.mem_map.mp mem
      exact based _ (first m)
    · split
      · exact name _ _
      · exact single _
  · exact single _

end Plain

end GWBasic.Proofs.Text.Control.Stack
