import GWBasic.Proofs.Text.Expression.Builtin.Integer
import GWBasic.Proofs.Text.Expression.Coercion.Word
import GWBasic.Proofs.Text.Guest.Peek

/-! PEEK converts the signed offset, locates the guest entry, and returns the byte as an integer. -/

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


open Guest

theorem lookup (h : Top w env shadow r loc lines last target st n xs textpc%L.peekByte_4 s m)
    (free : st.caller.two = none) (value : s.get .X17 = BitVec.ofNat 64 a) (bound : a < 65536) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last target st n xs textpc%L.functionInteger t u ∧
      t.get .X17 = BitVec.ofNat 64 (env.peek a).toNat ∧
      Console.cycle .terminal (gas+3603) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := s.put .X2 (s.get .X17)
  let z := q.put .X30 textpc%L.peekByte_12
  have fz : Frame s z [.X2,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have link : CPU.returnPC z .X30 = textpc%L.peekByte_12 := by
    unfold CPU.returnPC z;rw [get_put,ite_eq_left rfl];rfl
  obtain ⟨b,hb,kb,xb⟩ := h.machine.step (textstep%L.peekByte_4 s) (gas+3602)
  obtain ⟨d,hd,kd,xd⟩ := hb.step (textstep%L.peekByte_8 q) (gas+3601)
  have top := h.move fz hd (kb.trans kd) (two:=.inr free)
  have guest := top.active.saved.persistent.guest
  obtain ⟨j,y,e,ge,fy,he,ke,found,xe⟩ := Guest.find (s := z) hd (env := env) top.active.saved.variables guest
    (by simp [z,q,get_put,value]) bound (gas+6)
  rw [link] at he
  obtain ⟨l,rfl⟩ := splitGas j 6
  obtain ⟨g,t,u,le,ft,last',ku,byte,eq⟩ := Guest.get he found guest.length l
  have fr : Frame z t (.X17 :: Guest.changes) := (fy.weaken (by decide)).trans (ft.weaken (by decide))
  exact ⟨g,t,u,by omega,top.move fr last' (ke.trans ku) (two:=.inr free),by rw [byte,Entry.Packed.widen_nat],
    xb.trans (xd.trans (xe.trans eq))⟩

theorem peekBody (repair : Correction P) : Unary P .peek := by
  intro w shadow env r loc lines last target dst st n xs s m v gas c pending done h val _ enough cont
  simp only [Spec.Expression.unary,Fn.name,Action.bind,Action.environment]
  apply Coercion.wordCall repair pending _ h val.result (next := textpc%L.peekByte_4)
    (textstep%L.peekByte s) (need := budget st xs) (by omega) (by unfold budget;omega)
  intro t u z g top value le
  have pay := le
  unfold budget at pay
  obtain ⟨j,rfl⟩ := splitGas g 3606
  obtain ⟨l,q,b,bound,after,reg,step⟩ := lookup top rfl value z.toUInt16.toNat_lt (j+3)
  obtain ⟨y,rfl⟩ := splitGas l 3
  obtain ⟨a,d,wait,returned,eq⟩ := integer after reg (by have := (env.peek z.toUInt16.toNat).toNat_lt;omega) y
  rw [step,eq]
  simp
  exact cont wait returned (by omega)

theorem peek (repair : Correction P) : Operation P .peek :=
  unary repair rfl (peekBody repair)

end Builtin

end GWBasic.Proofs.Text.Expression
