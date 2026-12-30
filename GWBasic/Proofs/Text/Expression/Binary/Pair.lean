import GWBasic.Proofs.Text.Expression.Binary.Simple

/-! Both spellings of a two-character comparison select the same
relation. Spaces can occur between the two signs. -/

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


inductive Pair : Char → Char → Relation → Prop
  | le1 : Pair '<' '=' .le
  | le2 : Pair '=' '<' .le
  | ge1 : Pair '>' '=' .ge
  | ge2 : Pair '=' '>' .ge
  | ne1 : Pair '<' '>' .ne
  | ne2 : Pair '>' '<' .ne

theorem pair {d : Char} {rel : Relation} (h : Input r (.char c::xs)) (sign : Pair c d rel)
    (second : spaces xs = .char d :: ys) : Decoded r (.char c::xs) := by
  obtain ⟨mid,fst,start⟩ := h.punct (by cases sign <;> decide)
  rw [second] at mid fst
  obtain ⟨input,snd,next⟩ := mid.punct (by cases sign <;> decide)
  have tail : spaces (args xs) = .char d :: args ys := by
    rw [←trimmed h.toTail.toTokens.tail,second,next]
  refine ⟨.arithmetic (.test rel),args ys,spaces ys,?_,input,fst.trans snd,
    trimmed mid.toTail.toTokens.tail,.first rfl (by cases sign <;> rfl) ?_⟩
  · rw [start,Incoming.unroll _ (by cases sign <;> intro t <;> simp)]
    cases sign <;> simp only [Incoming.arithmetic,Spec.Parser.operator?,tail] <;> rfl
  · rw [second]
    exact .two (by unfold joins;cases sign <;> decide) (by cases sign <;> rfl)

end Binary

end GWBasic.Proofs.Text.Expression
