import GWBasic.Proofs.Text.Statement.Advance
import GWBasic.Proofs.Text.Statement.DataStep

/-! Synchronize one DATA field character with the independent
statement splitter. A packed number cannot occur in a literal field. -/

namespace GWBasic.Proofs.Text.Statement.Data

open Interactive
open Interactive.Entry.Store.Extended (CodeOK tag_ok)
open Interactive.Entry.Flow (Shape)
open Interactive.Entry.Flow.Lexical (field stepMode)
open Spec (Code Token)
open Spec.Parser (splitStatement skipSeparators)
open Record (unpack expandByte)

variable {c : Char} {t : Token} {xs : Code}

def rest (q : Bool) (ts : Code) := (splitStatement.split true q (unpack ts)).2

theorem literal (q : Bool) (shape : Shape (field q) (unpack (t::xs))) :
    ∃ c, t = .char c := by
  cases t with
  | char c => exact ⟨_,rfl⟩
  | _ => exact Shape.literal (xs := unpack xs) shape (by cases q <;> decide)

private theorem ordinary (q : Bool) (ts : Code)
    (plain : ∀ t ∈ ts, t ≠ .char ':' ∧ t ≠ .char '"')
    (shape : Shape (field q) (ts ++ unpack xs)) :
    Shape (field q) (unpack xs) ∧ (splitStatement.split true q (ts ++ unpack xs)).2 = rest q xs := by
  induction ts with
  | nil => exact ⟨shape,rfl⟩
  | cons t ts ih =>
    obtain ⟨col,qt⟩ := plain t (by simp)
    obtain ⟨d,rfl⟩ := Shape.literal shape (by cases q <;> decide)
    have ne : d ≠ ':' := fun eq => col (congrArg Token.char eq)
    have no : d ≠ '"' := fun eq => qt (congrArg Token.char eq)
    have step := Shape.step shape
    have same : stepMode (field q) (.char d) = field q := by
      cases q <;> simp [stepMode,field,no,ne]
    rw [same] at step
    obtain ⟨after,eq⟩ := ih (fun a h => plain a (by simp [h])) step
    exact ⟨after,by simp [splitStatement.split,no,ne,eq]⟩

theorem decode (q : Bool) (ok : CodeOK (.char c :: xs))
    (shape : Shape (field q) (unpack (.char c :: xs)))
    (more : ¬ (q = false ∧ c = ':')) :
    let mode := if c = '"' then !q else q
    Shape (field mode) (unpack xs) ∧ rest q (.char c :: xs) = rest mode xs := by
  change Shape (field q) (expandByte c ++ unpack xs) at shape
  change Shape _ _ ∧ (splitStatement.split true q (expandByte c ++ unpack xs)).2 = _
  by_cases large : 126 < c.toNat
  · have all : ∀ b : UInt8, 126 < b.toNat → ∀ t ∈ expandByte (Char.ofNat b.toNat),
        t ≠ .char ':' ∧ t ≠ .char '"' := by decide +kernel
    specialize all c.toNat.toUInt8
    rw [char_code ok, Interactive.Entry.Store.Extended.printable_byte (ok c (by simp))] at all
    have ne : c ≠ '"' := fun eq => by subst c; revert large; decide
    simp only [ne,ite_false]
    exact ordinary q _ (all large) shape
  have raw : expandByte c = [.char c] := by simp [expandByte, Nat.le_of_not_gt large]
  rw [raw,List.singleton_append] at shape ⊢
  have tail := shape.step
  cases q <;> by_cases qt : c = '"' <;> by_cases col : c = ':' <;>
    simp_all [field,stepMode,splitStatement.split,rest]

theorem colon (shape : Shape (field false) (unpack (.char ':' :: xs))) (ok : CodeOK xs) :
    Shape .code (rest false (.char ':' :: xs)) ∧
    unpack (skipSeparators (.char ':' :: xs)) = rest false (.char ':' :: xs) := by
  change Shape (field false) (.char ':' :: unpack xs) at shape
  have after : Shape .code (unpack xs) := shape.step
  exact ⟨after.separators,(skip_source ok).symm⟩

theorem test (q : Bool) (ok : CodeOK (.char c :: xs)) :
    next q c.toNat.toUInt8 = if q = false ∧ c = ':' then textpc%L.afterStatement
      else loop (if c = '"' then !q else q) := by
  have all : ∀ b : UInt8, b ≠ 0 → next q b =
      if q = false ∧ Char.ofNat b.toNat = ':' then textpc%L.afterStatement
      else loop (if Char.ofNat b.toNat = '"' then !q else q) := by cases q <;> decide +kernel
  specialize all c.toNat.toUInt8 (tag_ok ok).1
  rwa [char_code ok] at all

end GWBasic.Proofs.Text.Statement.Data
