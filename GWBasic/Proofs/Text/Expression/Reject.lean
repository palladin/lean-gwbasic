import GWBasic.Proofs.Text.Expression.Route
import GWBasic.Proofs.Text.Expression.Tagged
import GWBasic.Proofs.Interactive.Control.Character

/-! Reject a statement name or an ordinary non-operand before evaluating
any following parenthesized expression. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)
open Temps (At Count Kept Init)

variable {v : Value}

namespace Reject

open Statement (marker nameOf)
open Interactive.Entry.Flow (head_cons upperChar)

private def names : List String := ["INKEY","MID","CHR","STRING","STR","VAL","ASC","INT","PEEK","LEN"]

private theorem uncallable {word : String} (n : Nat) (a : c.isAlpha)
    (id : Spec.identifier (.char c :: xs) = (word,ys))
    (reserved : Spec.textKeywords.contains word) (other : word ∉ names) :
    Spec.Expression.primary w (n+1) (.char c :: xs) = throw (Spec.Error.basic .syntaxError) := by
  have qt : c ≠ '"' := by intro eq;subst c;contradiction
  have plus : c ≠ '+' := by intro eq;subst c;contradiction
  have minus : c ≠ '-' := by intro eq;subst c;contradiction
  have par : c ≠ '(' := by intro eq;subst c;contradiction
  rw [Spec.Expression.primary]
  · simp only [a,id,reserved,↓reduceIte]
    split
    all_goals first | exact False.elim (other (by decide)) | rfl
  all_goals simp [qt,plus,minus,par]

theorem reserved (valid : Tokens (.char c :: xs)) (align : Aligned (.char c :: xs))
    (big : 126 < c.toNat) (kind : Primary.kind c.toNat.toUInt8 = .number) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (.char c :: xs)) = throw (Spec.Error.basic .syntaxError) := by
  have table : ∀ b : UInt8, marker b → Primary.kind b = .number →
      (Record.expandByte (Char.ofNat b.toNat)).head?.any (fun t =>
        match t with | .char a => a.isAlpha | _ => false) ∧ nameOf b ∉ names := by decide +kernel
  obtain ⟨alpha,other⟩ := table _ ((valid.known c (by simp)).resolve_left (by omega)) kind
  rw [Statement.char_code valid.ok] at alpha
  obtain ⟨id,used⟩ := marker_name valid align big
  change Spec.identifier (args (.char c :: xs)) = _ at id
  change Spec.identifier (splitArgs (Record.expandByte c ++ unpack xs)).1 = _ at id
  change Spec.Expression.primary w (n+1) (splitArgs (Record.expandByte c ++ unpack xs)).1 = _
  cases eq : Record.expandByte c with
  | nil => rw [eq] at alpha;contradiction
  | cons t ts =>
    rw [eq] at alpha id
    cases t with
    | char d =>
      change d.isAlpha = true at alpha
      rw [List.cons_append,split_cons _ (by intro h;cases h;contradiction)
        (by intro h;cases h;contradiction) (by intro h;cases h;contradiction)] at id ⊢
      exact uncallable n alpha id used other
    | _ => contradiction


private theorem letter (n : Nat) (a : c.isAlpha = false) (d : c.isDigit = false)
    (point : c ≠ '.') (quote : c ≠ '"') (plus : c ≠ '+') (minus : c ≠ '-') (par : c ≠ '(') :
    Spec.Expression.primary w (n+1) (.char c :: xs) = throw (Spec.Error.basic .syntaxError) := by
  rw [Spec.Expression.primary]
  · simp only [a,d,Spec.Parser.primary,point,beq_iff_eq,Bool.false_eq_true,↓reduceIte]
  all_goals simp [quote,plus,minus,par]

theorem source (h : Input r xs) (n : Nat) (kind : Primary.kind (head xs) = .number)
    (skip : Unary.start (head xs) = textpc%L.unary_48) (bad : route (head xs) = textpc%L.variable) :
    Spec.Expression.primary w (n+1) (args xs) = throw (Spec.Error.basic .syntaxError) := by
  have valid := h.toTail.toTokens
  cases xs with
  | nil => contradiction
  | cons t xs =>
    rw [head_cons] at kind skip bad
    cases t with
    | numeric v =>
      cases v <;> simp [Interactive.Entry.Store.tag,tokenBytes,Spec.Value.kind] at bad <;> contradiction
    | keyword k =>
      rw [show args (.keyword k :: xs) = .keyword k :: args xs by rfl]
      cases k <;> first | contradiction | rfl
    | char c =>
      by_cases big : 126 < c.toNat
      · exact reserved valid h.aligned big kind n
      have small : c.toNat ≤ 126 := by omega
      have all : ∀ b : UInt8, Primary.kind b = .number → Unary.start b = textpc%L.unary_48 →
          route b = textpc%L.variable →
          let x := Char.ofNat b.toNat
          (¬(65 ≤ x.toNat ∧ x.toNat < 91)) ∧ x.isDigit = false ∧ x ≠ '.' ∧ x ≠ '"' ∧
          x ≠ '+' ∧ x ≠ '-' ∧ x ≠ '(' ∧ x ≠ ':' ∧ x ≠ '\'' := by decide +kernel
      have test := all c.toNat.toUInt8 kind skip bad
      rw [Statement.char_code valid.ok] at test
      obtain ⟨alpha,digit,dot,qt,plus,minus,par,col,com⟩ := test
      have eq : unpack (.char c :: xs) = .char c :: unpack xs := by
        simp [unpack,Record.unpackToken,Record.expandByte,small]
      have shape := h.shape
      rw [eq] at shape
      have a : c.isAlpha = false := Bool.eq_false_iff.mpr (mt (upperChar (shape.char rfl)).mp alpha)
      rw [args,eq,split_cons _ (by simpa) (by simpa) (by simpa)]
      exact letter n a digit dot qt plus minus par
    | _ => contradiction

end Reject

end Number


end GWBasic.Proofs.Text.Expression
