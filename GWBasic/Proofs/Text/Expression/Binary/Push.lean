import GWBasic.Proofs.Text.Expression.Binary.Read

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (splitGas)
open Kraken.AArch64 (MachineState XReg)
open Interactive.Entry.Flow (packed head size)
open Statement (Fragment Cursor)
open Spec (Code Token Datum)
open Temps (At Kept Init)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {last : Nat} {a n need : Nat} {v : Datum} {pending : Spec.Pending} {k : Success}
  {st : Stack} {b : UInt8}

namespace Binary

open Spec.Expression (Infix)
open Interactive.Entry.Store (tag)
open Interactive.Entry (Writes)

variable {op : Infix} {zs : Code} {x y : Token} {i : Nat}

/-! A bounded write in the operator area preserves both forms of the
statement cursor and every earlier operator and string slot. -/

section
variable {rs : List XReg} {bs : List UInt8}

theorem cursor (before : Cursor last (packed xs) s) (lo : last < i)
    (wr : Writes s t i bs rs) (fits : i + bs.length ≤ 65536)
    (ptr : XReg.X4 ∉ rs := by decide) (look : XReg.X1 ∉ rs := by decide) :
    Cursor last (packed xs) t := by
  refine ⟨before.fits,before.size,wr.preserve fits before.data ?_ ?_,
    (wr.reg _ ptr).trans before.ptr,(wr.reg _ look).trans before.head⟩
  all_goals have := before.size;rw [List.length_append,List.length_singleton];omega

abbrev changes : List XReg := tagRegs ++ readRegs ++ headerRegs

theorem rebuild (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (val : ValueAt st.floor n s m.data v) (room : st.room zs)
    (first : Consumed zs xs) (second : Consumed xs ys) (input : Input r ys)
    (wr : Writes s t (64000+st.bytes.length) (saved v (s.get .X17) op) changes)
    (ptr : t.get .X6 = .ofNat 64 (64000+st.bytes.length+count v+3))
    (cur : Cursor last (packed ys) t) (after : At n textpc%L.unary t u)
    (kept : CPU.PreservesUpper m.data u.data) :
    Top w env shadow r loc lines last dst (save st v (s.get .X17) n op) n ys textpc%L.unary t u := by
  have limit := Stack.limit h.room
  have fits : 64000 + st.bytes.length + (saved v (s.get .X17) op).length ≤ 65536 := by
    rw [saved_length]
    have := (sizes v (s.get .X17)).2
    omega
  have preserve : Stack.Preserved s t := Interactive.Entry.Scratch.writes wr (by omega) fits
  have cap := h.capacity
  have := second.shorter
  refine ⟨h.ok,input,Stack.source h.source preserve,
    Stack.active h.active preserve after (Kept.upper (n := n) kept),cur,after.area.count,by omega,
    ⟨?_,?_,Nat.le_refl _,?_,h.stack.native.keep (Kept.upper (n := n) kept)⟩,
    Binary.room room first second,?_,
    by have := h.depth;change 196608 + 256 + 128 * (args ys).length ≤ st.sp;omega,
    h.saved.keep (wr.reg _ (by decide)) (.upper kept) (.scratch preserve)⟩
  · rw [saved_bytes,bytesAt.append]
    exact ⟨wr.preserve fits h.stack.bytes (by omega) (.inl (by omega)),wr.bytes fits⟩
  · rw [saved_bytes,List.length_append,saved_length,ptr,Nat.add_assoc,Nat.add_assoc]
  · have old : ∀ i str, (i,str) ∈ st.saved → i.toNat < n ∧ StringAt u.data i str := by
      intro i str mem
      obtain ⟨lt,slot⟩ := h.stack.saved i str mem
      exact ⟨Nat.lt_of_lt_of_le lt h.stack.floor,slot.keep kept⟩
    cases v with
    | num _ => exact old
    | str str =>
      intro i str' mem
      rcases List.mem_cons.mp mem with e|prev
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        cases val.result with
        | str _ slot => exact ⟨(val.slot _ rfl).2,slot.keep kept⟩
      exact old i str' prev
  · unfold CPU.returnPC;rw [preserve.reg _ (by decide)];exact h.link

end

/-! Save a complete pending operation and return to the unary
entry. Every write and skipped source byte is accounted for. -/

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
