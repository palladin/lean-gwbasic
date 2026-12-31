import GWBasic.Proofs.Text.Expression.Token
import GWBasic.Proofs.Text.Expression.Nested

/-! Exactly the nine built-in function tokens that take parenthesized arguments. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData)
open Interactive.Entry.Flow (head)
open Control (Tokens)
open Spec (Code Token Datum)

variable {t : CPU.State} {d : MachineData} {xs ys : Code} {a : Nat} {v : Datum} {k : Success}
  {b : UInt8}

namespace Builtin

open Screen (mark)

inductive Fn
  | chr | string | asc | val | mid | str | int | peek | len
  deriving DecidableEq, Repr

namespace Fn

def byte : Fn → UInt8
  | .chr => 200
  | .string => 201
  | .asc => 202
  | .val => 203
  | .mid => 206
  | .str => 208
  | .int => 211
  | .peek => 212
  | .len => 213

def name : Fn → String
  | .chr => "CHR$"
  | .string => "STRING$"
  | .asc => "ASC"
  | .val => "VAL"
  | .mid => "MID$"
  | .str => "STR$"
  | .int => "INT"
  | .peek => "PEEK"
  | .len => "LEN"

def dollar : Fn → Bool
  | .chr | .string | .mid | .str => true
  | _ => false

def token (f : Fn) : Token := mark f.byte

theorem large (f : Fn) : 126 < f.byte.toNat := by cases f <;> decide

theorem head_eq (f : Fn) (xs : Code) : head (f.token :: xs) = f.byte := by cases f <;> rfl

theorem casesOf (h : Primary.kind b = .call) : ∃ f : Fn, b = f.byte := by
  have table : ∀ a : UInt8, Primary.kind a = .call →
      a = 200 ∨ a = 201 ∨ a = 202 ∨ a = 203 ∨ a = 206 ∨ a = 208 ∨ a = 211 ∨ a = 212 ∨ a = 213 := by decide +kernel
  rcases table b h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.chr,rfl⟩
  · exact ⟨.string,rfl⟩
  · exact ⟨.asc,rfl⟩
  · exact ⟨.val,rfl⟩
  · exact ⟨.mid,rfl⟩
  · exact ⟨.str,rfl⟩
  · exact ⟨.int,rfl⟩
  · exact ⟨.peek,rfl⟩
  · exact ⟨.len,rfl⟩

theorem decode (valid : Tokens xs) (call : Primary.kind (head xs) = .call) :
    ∃ (f : Fn) (ys : Code), xs = f.token :: ys := by
  obtain ⟨f,eq⟩ := casesOf call
  have other : ∀ kw, keywordByte kw ≠ f.byte := by
    intro kw
    cases kw <;> cases f <;> decide
  exact ⟨f, valid.character eq other (by have := f.large; omega)⟩

end Fn

end Builtin
end GWBasic.Proofs.Text.Expression
