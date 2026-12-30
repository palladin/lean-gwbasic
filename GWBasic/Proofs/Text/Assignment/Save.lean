import GWBasic.Proofs.Text.Assignment.Restore

/-! Keep the address and type on the native stack while the shared parser evaluates the right-hand side. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}

open Calls (frame Space Slot SavedSlots)
open ImageIndex (opcode)
variable {prior : Spec.Environment} {before : CPU.State} {prev : MachineData}


verify_text L.storeNamed_24 .. L.storeNamed_28

theorem save (h : Top w env shadow r loc lines last dst {} n (.char '=' :: xs) textpc%L.storeNamed_16 s m)
    (addr : s.get .X19 = .ofNat 64 pos) (width : s.get .X15 = tag sym.kind) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last textpc%L.storeNamed_32
      (savedTarget pos sym env s m.data) n (spaces xs) textpc%L.unary t u ∧ Init t ∧
      Console.cycle .terminal (gas+7+skipCost xs+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data 262144 := Space.live h
  have op : opcode textpc%L.storeNamed_16 = Calls.push 16 := rfl
  obtain ⟨a,ha,sa,ka,_,ea⟩ := Calls.adjust (cap:=262144) (q:=262128) h.machine sp
    (by decide) (by decide) (by decide) (by rw [op];exact Calls.sub (off:=16) sp (by decide) _) (gas+7+skipCost xs+1)
  obtain ⟨b,hb,sb,kb,ptr,ty,_,eb⟩ := Calls.store ha sa .X19 .X15 0 (cap:=262144)
    (by decide) (by decide) (gas+7+skipCost xs)
  rw [addr] at ptr
  rw [width] at ty
  have saved : SavedSlots b.data 262128 (slots pos sym) := by
    intro i word mem
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by decide,by decide,ptr⟩
    · exact ⟨by decide,by decide,ty⟩
  obtain ⟨c,d,fr,last',cur,kc,ec⟩ := hb.next (b:=61) (dst:=textpc%L.storeNamed_28)
    h.input.toTail.toTokens.tail h.cursor (textstep%L.storeNamed_24 s) (gas+7)
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have read := Calls.enter h fr last' (sb.keep kc) ((ka.trans kb).trans (.upper kc))
    (by decide) (by decide) (saved.keep (by decide) kc) 0 input used cur
  obtain ⟨t,u,ft,last,init,empty,ret,ku,eu⟩ := Temps.enter (dst:=textpc%L.storeNamed_32)
    last' (textstep%L.storeNamed_28 c) gas
  refine ⟨t,u,⟨read.ok,input,read.source.keep ft,(Kept.upper (n:=n) ku).active ft read.active last,
    keep read.cursor ft,last.area.count,read.capacity,⟨bytesAt.nil,empty,Nat.zero_le _,by simp [savedTarget,frame,outer],
      read.stack.native.keep (Kept.upper (n:=n) ku)⟩,read.room,ret,read.depth,?_⟩,
    init,ea.trans (eb.trans (ec.trans eu))⟩
  refine ⟨?_,?_⟩
  · intro x eq
    cases Option.some.inj eq
    exact (ft.reg _ (by decide)).trans (fr.reg _ (by decide))
  · intro e d eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨.start,.start (h.machine.rep.state.data.pc s.pc)
      ((ka.trans kb).fields.trans (.upper (kc.trans ku))) (.same (ft.mem.trans fr.mem))⟩

end GWBasic.Proofs.Text.Assignment
