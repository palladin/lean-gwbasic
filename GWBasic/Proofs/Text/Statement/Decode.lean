import GWBasic.Proofs.Text.Statement.Direct
import GWBasic.Proofs.Text.Unpack

/-! Relate the first unconsumed token and the suffix in the two
representations. Quoted and numeric payload bytes are never tested as
separators by these lemmas. -/

namespace GWBasic.Proofs.Text.Statement

open AArch64 Interactive
open Interactive.Entry.Store.Extended (CodeOK tag tag_ok)
open Spec (Code Token Keyword)
open Spec.Tokenizer
open Record (unpack unpackToken expandByte)

def marker (b : UInt8) := Interpreter.textKeywords.any (·.token.toUInt8 == b)

def Valid (xs : Code) := ∀ c, Token.char c ∈ xs → c.toNat ≤ 126 ∨ marker c.toNat.toUInt8

theorem Valid.sub {xs ys} (h : Valid xs) (le : ys ⊆ xs) : Valid ys :=
  fun c m => h c (le m)

private theorem known {ts b} (m : wordByte ts = some b) : marker b := by
  unfold wordByte at m
  split at m
  · generalize eq : Interpreter.textKeywords.find? _ = k at m
    cases k with
    | none => contradiction
    | some key =>
      obtain rfl := Option.some.inj m
      exact List.any_eq_true.mpr ⟨key,List.mem_of_find?_eq_some eq,by simp⟩
  · contradiction

private theorem valid_pack (fuel : Nat) (target : Bool) {cs : List Char}
    (h : Interactive.Entry.Store.Text cs) : Valid (Record.pack fuel target cs) := by
  induction fuel generalizing target cs with
  | zero => intro c hc; contradiction
  | succ k ih =>
    cases cs with
    | nil => intro c hc; contradiction
    | cons c cs =>
      intro d hd
      obtain ⟨ok,tail⟩ := Interactive.Entry.Store.chunk_ok h target
      rw [Record.pack] at hd
      rcases List.mem_append.mp hd with front | back
      · unfold Record.unit at front
        split at front
        · exact .inl (ok d front).2
        · rename_i b m
          obtain rfl := Token.char.inj (List.mem_singleton.mp front)
          rw [Interactive.Entry.Reader.char_code,show b.toNat.toUInt8 = b by simp]
          split at m
          · exact .inr (known m)
          · contradiction
      · exact ih _ tail _ back

theorem valid (row : Row) : Valid row.encoded.body := by
  apply valid_pack
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact row.legal.printable b hb

variable {xs : Code} {t : Token}

theorem first_token (t : Token) (xs : Code) : ((t :: xs).flatMap tokenBytes).headD 0 = tag t := by
  have pos : 0 < (tokenBytes t).length := by
    rw [token_size]
    cases t with
    | numeric v => cases v <;> simp [Token.size]
    | _ => simp [Token.size]
  rw [List.flatMap_cons, tag]
  cases eq : tokenBytes t with
  | nil => rw [eq] at pos; contradiction
  | cons => rfl

theorem char_code {c : Char} (ok : CodeOK (.char c :: xs)) :
    Char.ofNat c.toNat.toUInt8.toNat = c := by
  rw [Interactive.Entry.Store.Extended.printable_byte (ok c (by simp)), Char.ofNat_toNat]

def separators (t : Token) := t == .char ' ' || t == .char ':'

private theorem skip_tag (ok : CodeOK (t :: xs)) :
    (tag t == 32 || tag t == 58) = separators t := by
  cases t with
  | keyword k => cases k <;> decide +kernel
  | char c =>
    have h : ∀ b : UInt8, (b == 32 || b == 58) = separators (.char (Char.ofNat b.toNat)) :=
      by decide +kernel
    specialize h c.toNat.toUInt8
    rw [char_code ok] at h
    exact h
  | numeric v => cases v <;> rfl
  | _ => rfl

theorem skip_raw (ok : CodeOK xs) :
    skip (xs.flatMap tokenBytes) = (Spec.Parser.skipSeparators xs).flatMap tokenBytes := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases sep : separators t
    · simp [separators] at sep
      rcases sep with rfl | rfl <;> exact ih ok.tail
    · change skip _ = ((t :: xs).dropWhile separators).flatMap tokenBytes
      rw [List.dropWhile_cons_of_neg sep, List.flatMap_cons, skip]
      rw [← skip_tag ok] at sep
      unfold tag at sep
      cases eq : tokenBytes t with
      | nil =>
        have := (tag_ok ok).2.1
        rw [eq, List.length_nil] at this; omega
      | cons a as =>
        rw [eq, List.headD_cons] at sep
        rw [List.cons_append, List.dropWhile_cons_of_neg (p := fun b => b == 32 || b == 58) sep]

theorem expanded_head (ok : CodeOK (t :: xs)) :
    ∃ a as, unpackToken t = a :: as ∧ (separators a = separators t) ∧
      (a = .char ' ' ↔ t = .char ' ') ∧ (a = .char ':' ↔ t = .char ':') ∧
      (a = .char '\'' ↔ t = .char '\'') := by
  cases t with
  | char c =>
    have all : ∀ b : UInt8, let d := Char.ofNat b.toNat
        let a := (expandByte d).headD (.char ' ')
        (expandByte d).isEmpty = false ∧ separators a = separators (.char d) ∧
        (a = .char ' ' ↔ Token.char d = .char ' ') ∧ (a = .char ':' ↔ Token.char d = .char ':') ∧
        (a = .char '\'' ↔ Token.char d = .char '\'') := by decide +kernel
    specialize all c.toNat.toUInt8
    rw [char_code ok] at all
    dsimp only at all
    change ∃ a as, expandByte c = a :: as ∧ _
    cases eq : expandByte c with
    | nil => rw [eq] at all; exact False.elim (Bool.false_ne_true all.1.symm)
    | cons a as =>
      rw [eq] at all
      exact ⟨a,as,rfl,all.2⟩
  | _ => exact ⟨_,_,rfl,rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem skip_source (ok : CodeOK xs) :
    Spec.Parser.skipSeparators (unpack xs) = unpack (Spec.Parser.skipSeparators xs) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases sep : separators t
    · simp [separators] at sep
      rcases sep with rfl | rfl <;> exact ih ok.tail
    · change ((unpackToken t ++ unpack xs).dropWhile separators) = unpack ((t :: xs).dropWhile separators)
      rw [List.dropWhile_cons_of_neg sep]
      obtain ⟨a,as,first,same,_⟩ := expanded_head ok
      change _ = unpackToken t ++ unpack xs
      rw [first,List.cons_append,
        List.dropWhile_cons_of_neg (fun eq => sep (same.symm.trans eq))]

def normalized (r : Fragment) := Spec.Parser.skipSeparators r.encoded.body

theorem physical {r : Fragment} (ok : CodeOK r.encoded.body) :
    body r = (normalized r).flatMap tokenBytes := skip_raw ok

theorem semantic {r : Fragment} (ok : CodeOK r.encoded.body) :
    Spec.Parser.skipSeparators r.source.body = unpack (normalized r) := by
  rw [← r.inverse, skip_source ok]
  rfl

end GWBasic.Proofs.Text.Statement
