import GWBasic.Proofs.Text.Expression.Binary.Read

/-! A bounded write in the operator area preserves both forms of the
statement cursor and every earlier operator and string slot. -/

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

end Binary

end GWBasic.Proofs.Text.Expression
