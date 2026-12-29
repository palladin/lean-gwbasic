import GWBasic.Proofs.Interactive.Input.Text

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token spaces)
open Printing (chars quoted split_quote quoted_parts)

variable {xs ys tail : Code} {cs : List Char}

/-- A quoted prompt may contain colons or apostrophes. The separator
after the closing quote decides whether to append a question mark. -/
def suffixRequest (p : Spec.Cursor) (cs : List Char) (ys : Code) :=
  match (splitArgs ys).1 with
  | .char ';' :: args =>
    (Spec.targets (spaces args)).map fun names =>
      Spec.Request.mk (Spec.expand (chars cs) ++ "? ") names {p with body := (splitArgs ys).2}
  | .char ',' :: args =>
    (Spec.targets (spaces args)).map fun names =>
      Spec.Request.mk (Spec.expand (chars cs)) names {p with body := (splitArgs ys).2}
  | _ => none

theorem plain (p : Spec.Cursor) (no : ¬∃ tail, spaces xs = .char '"' :: tail) :
    parsed p xs = request p "? " (spaces xs) := by
  have neg := mt (splitChar (spaces xs) (c := '"') (by decide) (by decide)).mp no
  rw [parsed,Spec.inputRequest,request]
  · simp [Option.map_eq_bind,Function.comp_def]
  · exact fun tail h => neg ⟨tail,h⟩

private theorem dropText (no : '"' ∉ cs) (ys : Code) :
    (quoted (chars cs ++ ys)).1.drop (chars cs).length = (quoted ys).1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ne : c ≠ '"' := by intro eq; exact no (by simp [eq])
    have split : quoted (Token.char c :: (chars cs ++ ys)) =
        (.char c :: (quoted (chars cs ++ ys)).1,(quoted (chars cs ++ ys)).2) := by
      simp [quoted,Spec.Parser.splitStatement.split,ne]
    simp only [chars,List.map_cons,List.cons_append,List.length_cons,split,List.drop_succ_cons]
    exact ih (fun h => no (List.mem_cons_of_mem _ h))

theorem unclosed (p : Spec.Cursor) (args : spaces xs = .char '"' :: (chars cs ++ []))
    (no : '"' ∉ cs) : parsed p xs = none := by
  have take := (quoted_parts (tail := []) (ys := []) no (.inl ⟨rfl,rfl⟩)).1
  rw [parsed,args,split_quote,Spec.inputRequest]
  dsimp only
  rw [take,dropText no]; rfl

theorem quotedSpec (p : Spec.Cursor) (args : spaces xs = .char '"' :: (chars cs ++ .char '"' :: tail))
    (no : '"' ∉ cs) : parsed p xs = suffixRequest p cs (spaces tail) := by
  obtain ⟨take,_,_,rest⟩ := quoted_parts (tail := tail) no (.inr rfl)
  have close : quoted (.char '"' :: tail) = (.char '"' :: (splitArgs tail).1,(splitArgs tail).2) := by
    rw [quoted,Spec.Parser.splitStatement.split]; rfl
  rw [parsed,args,split_quote,Spec.inputRequest]
  dsimp only
  rw [take,dropText no,close,← rest,suffixRequest,split_spaces]
  simp only [Option.map_eq_bind,Function.comp_def,Option.bind_eq_bind,Option.bind_some]
  split <;> simp_all only [Option.pure_def] <;> rfl

theorem suffixSpec (p : Spec.Cursor) (cs : List Char) (tail : Code) (q : Bool) :
    let c := if q then ';' else ','
    suffixRequest p cs (.char c :: tail) =
      request p (Spec.expand (chars cs) ++ if q then "? " else "") (spaces tail) ∧
    (splitArgs (.char c :: tail)).2 = (splitArgs (spaces tail)).2 := by
  cases q <;> dsimp only [suffixRequest,request]
  all_goals
    rw [split_cons _ (by decide) (by decide) (by decide),split_spaces]
    simp

theorem badSuffix (p : Spec.Cursor) (cs : List Char) (noSemi : ¬∃ tail, ys = .char ';' :: tail)
    (noComma : ¬∃ tail, ys = .char ',' :: tail) : suffixRequest p cs ys = none := by
  have a := mt (splitChar ys (c := ';') (by decide) (by decide)).mp noSemi
  have b := mt (splitChar ys (c := ',') (by decide) (by decide)).mp noComma
  rw [suffixRequest]
  generalize (splitArgs ys).1 = args at *
  cases args with
  | nil => rfl
  | cons x args =>
    have semi : x ≠ .char ';' := by intro eq; exact a ⟨args,by rw [eq]⟩
    have comma : x ≠ .char ',' := by intro eq; exact b ⟨args,by rw [eq]⟩
    simp [semi,comma]

end GWBasic.Proofs.Interactive.Entry.Flow.Input
