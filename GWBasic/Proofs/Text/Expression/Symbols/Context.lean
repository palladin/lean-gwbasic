import GWBasic.Proofs.Text.Expression.Symbols.Stash

/-! An index expression can call the evaluator recursively. Name lookup owns 96 bytes below the caller's SP. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Spec (Code Datum Symbol)
open Calls (Slot Link SavedSlots)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {d e : MachineData}
  {n i j p last : Nat} {r : Fragment} {xs : Code} {b : UInt8} {st : Stack} {v : Datum}
  {sym : Symbol} {ix : List Nat} {ret : Int64} {dim : Bool}

def flag (dim : Bool) : Word := if dim then 1 else 0

structure Context (st : Stack) (dst ret : Int64) where
  p : Nat
  two : Word
  outer : Word
  lr : Word
  offset : p+96 = st.sp
  upper : st.sp ≤ 262144
  older : ∀ i value, (i,value) ∈ st.slots → st.sp ≤ i
  link : Link outer
  safe : Link lr
  target : Int64.ofUInt64 (UInt64.ofBitVec outer) = dst
  caller : ∀ x, st.caller.two = some x → two = x
  returnTo : Int64.ofUInt64 (UInt64.ofBitVec lr) = ret

namespace Context

variable {ctx : Context st dst ret}

def slots (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol) : List (Nat × Word) :=
  [(ctx.p,ctx.outer),(ctx.p+8,ctx.lr),(ctx.p+16,ctx.two),(ctx.p+24,.ofNat 64 (64000+st.bytes.length)),
   (ctx.p+32,.ofNat 64 ptr),(ctx.p+40,flag dim),(ctx.p+48,.ofNat 64 sym.name.length),
   (ctx.p+56,tag sym.kind)]

def base (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol) :=
  Calls.frame st ctx.p (ctx.slots ptr dim sym) 475000

def stack (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol) (ix : List Nat) :=
  let frame := ctx.base ptr dim sym
  Calls.localWord (Calls.localWord frame 72 (.ofNat 64 (ix[1]?.getD 0))) 64 (.ofNat 64 (ix[0]?.getD 0))

theorem credit (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol)
    (ix : List Nat) (xs : Code) :
    budget (ctx.stack ptr dim sym ix) xs = budget st xs + 475000 :=
  Calls.frame_budget st ctx.p (ctx.slots ptr dim sym) 475000 xs

theorem saved (h : Header d ctx.p s sym) (outer : s.get .X28 = ctx.outer)
    (lr : s.get .X30 = ctx.lr) (two : s.get .X2 = ctx.two)
    (six : s.get .X6 = .ofNat 64 (64000+st.bytes.length))
    (start : s.get .X4 = .ofNat 64 i) (mode : s.get .X3 = flag dim) :
    SavedSlots d ctx.p (ctx.slots i dim sym) := by
  intro j v mem
  have := ctx.offset
  have := ctx.upper
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals refine ⟨by omega,by omega,?_⟩
  · rw [←outer];exact h.outer
  · rw [←lr];exact h.back
  · rw [←two];exact h.two
  · rw [←six];exact h.stack
  · rw [←start];exact h.start
  · rw [←mode];exact h.mode
  · exact h.length
  · exact h.width

theorem indexed (h : Top w env shadow r loc lines last target (ctx.base i dim sym) n xs pc s m)
    (first : Slot m.data (ctx.p+64) 0) (second : Slot m.data (ctx.p+72) 0) :
    Top w env shadow r loc lines last target (ctx.stack i dim sym []) n xs pc s m := by
  have b := h.stack.native
  have := ctx.offset
  have := ctx.upper
  refine ⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,h.capacity,
    ⟨h.stack.bytes,h.stack.top,h.stack.floor,h.stack.saved,⟨b.lower,b.upper,b.aligned,?_⟩⟩,h.room,h.link,h.depth,h.saved⟩
  intro j x mem
  change ctx.p ≤ j ∧ _
  rcases List.mem_cons.mp mem with e|prev
  · cases e;exact ⟨Nat.le_add_right _ 64,show ctx.p+64+8 ≤ 262144 by omega,first⟩
  rcases List.mem_cons.mp prev with e|prev
  · cases e;exact ⟨Nat.le_add_right _ 72,show ctx.p+72+8 ≤ 262144 by omega,second⟩
  exact b.saved _ _ prev

end Context

end GWBasic.Proofs.Text.Expression.Symbols
