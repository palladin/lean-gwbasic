import GWBasic.Proofs.Text.Expression.Binary.Symbol

/-! Each one-character operator consumes exactly one token before
skipping spaces. MOD uses a keyword byte. -/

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

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}


theorem single (valid : Tokens xs) (after : Input r (spaces xs)) (used : Consumed (x::xs) (spaces xs))
    (src : infix? (args (x::xs)) = some (rank op,op,args xs))
    (one : (tokenBytes x).length = 1) (test : priority (tag x) = CPU.widen (level op))
    (simple : level op ≠ 36) (code : tag x = byte op) : Decoded r (x::xs) :=
  ⟨op,_,_,src,after,used,trimmed valid,.first one test (.one (fun c => simple c.1) (by rw [code]))⟩

inductive Simple : Char → Infix → Prop
  | power : Simple '^' (.power)
  | times : Simple '*' (.arithmetic .times)
  | divide : Simple '/' (.arithmetic .divide)
  | quotient : Simple '\\' (.arithmetic .quotient)
  | plus : Simple '+' (.arithmetic .plus)
  | minus : Simple '-' (.arithmetic .minus)

theorem simple (h : Input r (.char c::xs)) (sign : Simple c op) : Decoded r (.char c::xs) := by
  obtain ⟨input,used,start⟩ := h.punct (by cases sign <;> decide)
  refine single (op := op) h.toTail.toTokens.tail input used ?_ rfl
    (by cases sign <;> rfl) (by cases sign <;> decide) (by cases sign <;> rfl)
  rw [start]
  cases sign
  · rw [infix?];rfl
  all_goals rw [Incoming.unroll _ (by intro t; simp)];rfl

theorem modulo (h : Input r (.keyword .modulo::xs)) : Decoded r (.keyword .modulo::xs) := by
  have shape : Shape .code (.keyword .modulo :: unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step
  have aligned : Aligned xs := by
    obtain ⟨k,t,cs,ok,start⟩ := h.aligned
    exact KeywordEnd.following (key := .modulo) (by decide) (by decide) ok [] start.symm
  have input : Input r (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have start : args (.keyword .modulo::xs) = .keyword .modulo :: args xs := rfl
  apply single (op := .arithmetic .modulo) tail.toTokens input _ _ rfl rfl (by decide) rfl
  · have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
    refine ⟨?_,?_,sameRest tail.toTokens,(Taken.one start).spaced⟩
    · rw [start,List.length_cons,trimmed tail.toTokens];omega
    · have := tail.toTokens.length
      change size (spaces xs) < size xs + 1
      omega
  · rw [start,Incoming.unroll _ (by intro t; simp)];rfl

end Binary

end GWBasic.Proofs.Text.Expression
