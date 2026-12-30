import GWBasic.Proofs.Text.Expression.Token
import GWBasic.Proofs.Text.Expression.Nested
import GWBasic.Proofs.Text.Screen.Mode

/-! Exactly the nine built-in function tokens that take parenthesized arguments. -/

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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}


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
  have hi := f.large
  have big : 126 < (head xs).toNat := by rw [eq];exact hi
  cases xs with
  | nil => contradiction
  | cons t xs =>
    rw [head_cons] at big eq
    refine ⟨f,xs,congrArg (· :: xs) ?_⟩
    cases t with
    | char d =>
      have code := Statement.char_code valid.ok
      change d.toNat.toUInt8 = f.byte at eq
      rw [eq] at code
      exact (congrArg Token.char code).symm
    | keyword k =>
      have other : ∀ k, Interactive.keywordByte k ≠ f.byte := by
        intro kw;cases kw <;> cases f <;> decide
      exact False.elim (other k eq)
    | numeric v => cases v <;> simp [Entry.Store.tag,tokenBytes,Spec.Value.kind] at big
    | _ => contradiction

end Fn

end Builtin

end GWBasic.Proofs.Text.Expression
