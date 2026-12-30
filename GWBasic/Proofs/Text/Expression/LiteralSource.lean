import GWBasic.Proofs.Text.Expression.Quotes

/-! The statement separator test is suspended for the entire quoted
string, including any colons or apostrophes inside it. -/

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

open Spec.Parser (splitStatement)
open Interactive.Entry.Flow (size_cons)

theorem Span.source (h : Span cs closed ys) :
    splitStatement.split false true (unpack (text cs closed ys)) =
      (text cs closed (args ys),rest ys) := by
  induction cs with
  | nil =>
    cases closed
    · rw [h.final rfl];rfl
    · rfl
  | cons c cs ih =>
    have small := (h.printable c (by simp)).2
    have ne := h.inside c (by simp)
    have one : unpack (text (c::cs) closed ys) = .char c :: unpack (text cs closed ys) := by
      simp [text,unpack,Record.unpackToken,Record.expandByte,small]
    rw [one,splitStatement.split]
    simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,
      Token.char.injEq,beq_iff_eq,ne,ih h.tail]
    rfl

theorem Span.split (h : Span cs closed ys) :
    splitArgs (unpack (quote :: text cs closed ys)) =
      (quote :: text cs closed (args ys),rest ys) := by
  change (quote :: (splitStatement.split false true (unpack (text cs closed ys))).1,
    (splitStatement.split false true (unpack (text cs closed ys))).2) = _
  rw [h.source]

theorem raw (cs : List Char) : Spec.expand (cs.map Token.char) = String.ofList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,Spec.expand]
    apply String.toList_inj.mp
    simp [ih]

theorem fields (h : Span cs closed ys) :
    (text cs closed (args ys)).takeWhile (· != quote) = cs.map Token.char ∧
    (text cs closed (args ys)).drop (cs.length+1) = args ys := by
  induction cs with
  | nil =>
    cases closed
    · rw [h.final rfl];exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have ne := h.inside c (by simp)
    obtain ⟨first,last⟩ := ih h.tail
    change (Token.char c :: text cs closed (args ys)).takeWhile _ = _ ∧ _
    rw [List.takeWhile_cons,ite_eq_left (by simp [quote,ne]),first]
    exact ⟨rfl,last⟩

theorem Span.literal {w : Spec.Workspace} (h : Span cs closed ys) (valid : Tokens ys) (fuel : Nat) :
    Spec.Expression.primary w (fuel+1) (args (quote :: text cs closed ys)) =
      pure (Spec.Datum.str (String.ofList cs),args (spaces ys)) := by
  rw [args,h.split,trimmed valid]
  obtain ⟨first,last⟩ := fields h
  change Spec.Expression.primary w (fuel+1) (.char '"' :: text cs closed (args ys)) = _
  rw [Spec.Expression.primary]
  · change pure (Spec.Datum.str (Spec.expand ((text cs closed (args ys)).takeWhile (· != quote))),
      spaces ((text cs closed (args ys)).drop (((text cs closed (args ys)).takeWhile (· != quote)).length+1))) = _
    rw [first,List.length_map,last,raw]
  all_goals simp

theorem tailTokens (valid : Tokens (quote :: text cs closed ys)) : Tokens ys := by
  apply valid.tail.sub
  have suf : List.IsSuffix ys (text cs closed ys) := by
    cases closed
    · exact ⟨cs.map Token.char,rfl⟩
    · exact ⟨cs.map Token.char ++ [quote],by simp [text,ending]⟩
  exact suf.subset

theorem Span.length (h : Span cs closed ys) :
    (args (quote :: text cs closed ys)).length = cs.length + (if closed then 1 else 0) +
      (args ys).length + 1 := by
  rw [args,h.split]
  cases closed <;> simp [text,ending] <;> omega

theorem bytes (cs : List Char) (closed : Bool) (ys : Code) :
    size (quote :: text cs closed ys) = cs.length + (if closed then 1 else 0) + size ys + 1 := by
  have cat : ∀ ds : List Char, size (ds.map Token.char ++ ending closed ys) =
      ds.length + size (ending closed ys) := by
    intro ds; induction ds with
    | nil => exact (Nat.zero_add _).symm
    | cons c ds ih =>
      rw [List.map_cons,List.cons_append,size_cons,ih,List.length_cons]
      change 1 + _ = _;omega
  rw [size_cons,text,cat]
  have len : size (ending closed ys) = (if closed then 1 else 0) + size ys := by
    cases closed
    · exact (Nat.zero_add _).symm
    · exact size_cons quote ys
  rw [len]
  change 1 + _ = _;omega

theorem Span.taken (h : Span cs closed ys) : Taken (quote :: text cs closed ys) ys := by
  let ds := '"' :: cs ++ if closed then ['"'] else []
  have small : ∀ c ∈ ds, c.toNat ≤ 126 := by
    intro c m
    change c ∈ '"' :: (cs ++ if closed then ['"'] else []) at m
    rcases List.mem_cons.mp m with rfl | m
    · decide
    rcases List.mem_append.mp m with inside | last
    · exact (h.printable _ inside).2
    split at last
    · cases List.mem_singleton.mp last;decide
    · contradiction
  refine Taken.text small ?_ ?_
  · simp [ds,text,ending,quote];split <;> rfl
  · rw [args,h.split]
    simp [ds,text,ending,quote];split <;> rfl

theorem Span.used (h : Span cs closed ys) (valid : Tokens ys) :
    Consumed (quote :: text cs closed ys) (spaces ys) := by
  have le : (spaces (args ys)).length ≤ (args ys).length := (List.dropWhile_suffix _).length_le
  have packedSize := valid.length
  refine ⟨by rw [h.length,trimmed valid];omega,by rw [bytes];omega,?_,h.taken.spaced⟩
  rw [sameRest valid,rest,rest,h.split]

end GWBasic.Proofs.Text.Expression.Literal
