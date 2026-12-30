import GWBasic.Proofs.Text.Expression.Builtin.Source
import GWBasic.Proofs.Text.Expression.Calls.Argument
import GWBasic.Proofs.Text.Expression.Calls.Frame
import GWBasic.Proofs.Text.Expression.Calls.Links
import GWBasic.Proofs.Text.Expression.Calls.Write

/-! The call frame keeps the outer operand pointer and two return addresses live through all arguments. -/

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

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)


structure Context (st : Stack) (dst : Int64) (f : Fn) where
  p : Nat
  two : Word
  outer : Word
  lr : Word
  offset : p + 80 = st.sp
  upper : st.sp ≤ 262144
  older : ∀ i value, (i,value) ∈ st.slots → st.sp ≤ i
  link : Link outer
  safe : Link lr
  target : Int64.ofUInt64 (UInt64.ofBitVec outer) = dst
  caller : ∀ x, st.caller.two = some x → two = x

/-- VAL can parse a fresh decimal string of up to 255 bytes. Reserve most
of the opening parenthesis budget until the argument returns. -/
def Fn.reserve : Fn → Nat
  | .val => 495000
  | _ => 0

theorem Fn.reserve_le (f : Fn) : f.reserve ≤ 495000 := by cases f <;> decide

namespace Context

def slots (c : Context st dst f) : List (Nat × Word) :=
  [(c.p,c.two), (c.p+8,.ofNat 64 (64000+st.bytes.length)),
   (c.p+16,c.outer), (c.p+24,c.lr), (c.p+32,CPU.widen f.byte)]

def stack (c : Context st dst f) : Stack :=
  {Calls.frame st c.p c.slots f.reserve with caller := {st.caller with two:=none}}

theorem credit (c : Context st dst f) (xs : Code) : budget c.stack xs = budget st xs + f.reserve :=
  Calls.frame_budget st c.p c.slots f.reserve xs

theorem save (c : Context st dst f) (h : At n textpc%L.callFunction s m) (sp : Space m.data (c.p+80))
    (lo : 196608 ≤ c.p) (two : s.get .X2 = c.two) (six : s.get .X6 = .ofNat 64 (64000+st.bytes.length))
    (outer : s.get .X28 = c.outer) (lr : s.get .X30 = c.lr)
    (fn : s.get .X1 = CPU.widen f.byte) (gas : Nat) :
    ∃ b, At n textpc%L.callFunction_16 s b ∧ Space b.data c.p ∧
      Calls.Preserved st.sp m.data b.data ∧ SavedSlots b.data c.p c.slots ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have hi := sp.upper
  have sub := Calls.sub (off := 80) sp (by omega) textpc%L.callFunction
  rw [Nat.add_sub_cancel] at sub
  obtain ⟨b,hb,sb,kb,_,eb⟩ := Calls.adjust (cap := c.p+80) h sp lo (by omega)
    (by have := sp.aligned;omega) sub (gas+3)
  obtain ⟨d,hd,sd,kd,d2,d6,_,ed⟩ := Calls.store hb sb .X2 .X6 0 (cap := c.p+80) (by omega) hi (gas+2)
  obtain ⟨a,ha,sa,ka,a28,a30,keepA,ea⟩ := Calls.store hd sd .X28 .X30 16 (cap := c.p+80) (by omega) hi (gas+1)
  obtain ⟨v,hv,sv,kv,v1,keepV,ev⟩ := Calls.saveWord ha sa (.reg .X1) 32 (cap := c.p+80) (by omega) hi gas
  rw [two] at d2
  rw [six] at d6
  rw [outer] at a28
  rw [lr] at a30
  rw [Calls.value,fn] at v1
  refine ⟨v,hv,sv,by rw [←c.offset];exact ((kb.trans kd).trans ka).trans kv,?_,
    eb.trans (ed.trans (ea.trans ev))⟩
  intro i x mem
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by omega,by omega,keepV _ _ (by omega) (by omega) (keepA _ _ (by omega) (by omega) d2)⟩
  · exact ⟨by omega,by omega,keepV _ _ (by omega) (by omega) (keepA _ _ (by omega) (by omega) d6)⟩
  · exact ⟨by omega,by omega,keepV _ _ (by omega) (by omega) a28⟩
  · exact ⟨by omega,by omega,keepV _ _ (by omega) (by omega) a30⟩
  · exact ⟨by omega,by omega,v1⟩

end Context

end Builtin

end GWBasic.Proofs.Text.Expression
