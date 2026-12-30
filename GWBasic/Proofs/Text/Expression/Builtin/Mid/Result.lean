import GWBasic.Proofs.Text.Expression.Builtin.Mid.Start

/-! Connect the three string operands to the checked copy loop and the common function epilogue. -/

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
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Mid

open Temps (ptr position plus)
open High (HasByte writeByte)
open Literal (Copied)
variable {j count first : Nat} {e : MachineData} {c : Context st dst .mid}

def Ordered (st : Stack) := ∀ (j : Word) (str : String), (j,str) ∈ st.saved → j.toNat < st.floor

theorem finishCall (repair : Correction P) (pending : Spec.Pending) (k : Success) (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last target (withFirst c i x first)
      n xs textpc%L.substringLength s m)
    (bounds : Ordered st) (pos : 0 < first) (lo : first ≤ 255) (size : count ≤ 255)
    (reg : s.get .X17 = BitVec.ofNat 64 count) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (close (.str (((x.drop (first-1)).take count).copy)) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  let len := (chars x first count).length
  have max : len ≤ 255 := by unfold len;rw [length];omega
  have room := enough
  unfold budget at room
  obtain ⟨l,rfl⟩ := splitGas gas (9*len+19)
  obtain ⟨q,a,fq,hq,span,kq,xq⟩ := init h bounds pos lo size reg (l+9*len+4)
  obtain ⟨g,t,b,le,ft,last',value,kt,xt⟩ := loop hq span len (by simp [len]) l
  obtain ⟨p,rfl⟩ := splitGas g 2
  obtain ⟨u,after,ku,val,eq⟩ := result last' value p
  have top := (release (st := c.stack) bounds (Calls.retrieve (Calls.retrieve h).2).2).2.2
  have fr := fq.trans (ft.weaken (by decide))
  have waiting := Waiting.ofTop top fr after ((kq.trans kt).trans ku) (by omega) (by omega)
  rw [←Nat.add_assoc l (9*len) 19,xq,xt,eq]
  exact finish repair pending k used waiting (val.weaken top.stack.floor) (by omega) cont

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
