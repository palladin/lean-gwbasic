import GWBasic.Proofs.Text.Expression.Binary.Rebuild

/-! Save a complete pending operation and return to the unary
entry. Every write and skipped source byte is accounted for. -/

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

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


theorem push (h : Top w env shadow r loc lines last dst st n xs textpc%L.priority_8 s m)
    (val : ValueAt st.floor n s m.data v) (tag : s.get .X5 = CPU.widen (level op))
    (room : st.room zs) (first : Consumed zs xs) (second : Consumed xs ys)
    (input : Input r ys) (symbols : Symbols op xs ys) (lo : need + 5 * size xs + 119 ≤ gas) :
    ∃ g t u, need + 5 * size ys ≤ g ∧
      Top w env shadow r loc lines last dst (save st v (s.get .X17) n op) n ys textpc%L.unary t u ∧
      Init t ∧ Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  let i := 64000 + st.bytes.length
  have fit : i + count v + 3 ≤ 65536 := by
    have := Stack.limit h.room
    have := (sizes v (s.get .X17)).2
    unfold i;omega
  have boundary := Stack.boundary h
  obtain ⟨j,rfl⟩ := splitGas gas 84
  obtain ⟨l,a,p,low,wr,ptr,atP,kp,x⟩ := header h.machine val.result h.stack.top fit j
  have cur := cursor h.cursor (by omega) wr (by
    rw [List.length_append,(sizes v _).1,List.length_singleton]
    unfold i at fit;omega)
  have prio := (wr.reg _ (by decide)).trans tag
  obtain ⟨k,b,q,mid,atQ,fb,oper,look,kq,y⟩ := operator (gas := l) (need := need+12)
    atP h.input.toTail.toTokens cur prio symbols (by omega)
  obtain ⟨g,rfl⟩ := splitGas k 12
  obtain ⟨t,run,final,last,init⟩ := pushInfix ((fb.reg _ (by decide)).trans ptr) fit
    oper ((fb.reg _ (by decide)).trans prio) 0
  obtain ⟨u,after,ku,z⟩ := atQ.path run g
  have next := cursor look (by omega) final (by simp;unfold i at fit;omega)
  have all : Writes s t i (saved v (s.get .X17) op) changes := by
    have prior := (wr.weaken (more := changes) (by decide)).after (fb.weaken (by decide))
    unfold saved
    rw [show (count v).toUInt8 :: [byte op,level op] = [(count v).toUInt8] ++ [byte op,level op] from rfl,
      ←List.append_assoc]
    apply prior.join
    rw [List.length_append,(sizes v _).1,List.length_singleton,←Nat.add_assoc]
    exact final.weaken (by decide)
  exact ⟨g,t,u,by omega,rebuild h val room first second input all last next after
    (kp.trans (kq.trans ku)),init,(x.trans y).trans z⟩

end Binary

end GWBasic.Proofs.Text.Expression
