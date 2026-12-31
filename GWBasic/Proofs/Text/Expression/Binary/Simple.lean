import GWBasic.Proofs.Text.Expression.Binary.Symbol

/-! Each one-character operator consumes exactly one token before
skipping spaces. MOD uses a keyword byte. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry.Flow (Shape space_free size)
open Statement (Fragment)
open Control (Tail Tokens)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)

variable {t : CPU.State} {r : Fragment} {xs : Code} {c : Char} {k : Success}

namespace Binary

open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)

variable {op : Infix} {tail : Code} {x : Token}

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
