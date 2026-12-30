import GWBasic.Proofs.Text.Expression.Symbols.Prepare
import GWBasic.Proofs.Text.Expression.Calls.Index
import GWBasic.Proofs.Text.Expression.Calls.Punctuation

/-! Keep the first subscript intact while evaluating and storing the optional second subscript. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}


theorem free (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol)
    (lo : 64 ≤ i) (hi : i + 8 ≤ 96) : Calls.Free (ctx.base ptr dim sym) i := by
  intro j x mem
  change j+8 ≤ ctx.p+i ∨ ctx.p+i+8 ≤ j
  rcases List.mem_append.mp mem with new|old
  · simp only [Context.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at new
    rcases new with h|h|h|h|h|h|h|h <;> omega
  · have := ctx.older _ _ old
    have := ctx.offset
    omega

theorem firstIndex (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [])
    n xs textpc%L.indexedName_8 s m) (value : s.get .X17 = .ofNat 64 i) (gas : Nat) :
    ∃ b, Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i]) n xs textpc%L.indexedName_12 s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨_,top⟩ := Calls.retrieve h
  have off := ctx.offset
  have hi := ctx.upper
  have spare : Calls.Free (Calls.localWord (ctx.base ptr dim sym) 72 0) 64 := by
    intro j v mem
    rcases List.mem_cons.mp mem with e|prev
    · cases e;exact .inr (Nat.le_refl _)
    · exact free ctx ptr dim sym (i:=64) (by decide) (by decide) _ _ prev
  obtain ⟨b,hb,_,eq⟩ := Calls.remember top 64 .X17 spare
    (show ctx.p+64+8 ≤ 262144 by omega) gas
  rw [value] at hb
  exact ⟨b,hb,eq⟩

theorem swap {x y : Word} (h : Top w env shadow r loc lines last target
    (Calls.localWord (Calls.localWord st i x) j y) n xs pc s m) :
    Top w env shadow r loc lines last target (Calls.localWord (Calls.localWord st j y) i x) n xs pc s m := by
  have b := h.stack.native
  refine ⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,h.capacity,
    ⟨h.stack.bytes,h.stack.top,h.stack.floor,h.stack.saved,⟨b.lower,b.upper,b.aligned,?_⟩⟩,h.room,h.link,h.depth,h.saved⟩
  intro k v mem
  apply b.saved
  simp only [Calls.localWord,List.mem_cons] at mem ⊢
  exact or_left_comm.mp mem

theorem secondIndex (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i])
    n xs textpc%L.indexedName_32 s m) (value : s.get .X17 = .ofNat 64 j) (gas : Nat) :
    ∃ b, Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i,j]) n xs textpc%L.indexedName_36 s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨_,top⟩ := Calls.retrieve (swap h)
  have off := ctx.offset
  have hi := ctx.upper
  have spare : Calls.Free (Calls.localWord (ctx.base ptr dim sym) 64 (.ofNat 64 i)) 72 := by
    intro k v mem
    rcases List.mem_cons.mp mem with e|prev
    · cases e;exact .inl (Nat.le_refl _)
    · exact free ctx ptr dim sym (i:=72) (by decide) (by decide) _ _ prev
  obtain ⟨b,hb,_,eq⟩ := Calls.remember top 72 .X17 spare
    (show ctx.p+72+8 ≤ 262144 by omega) gas
  rw [value] at hb
  exact ⟨b,swap hb,eq⟩

end GWBasic.Proofs.Text.Expression.Symbols
