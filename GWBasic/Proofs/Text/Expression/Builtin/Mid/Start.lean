import GWBasic.Proofs.Text.Expression.Builtin.Mid.Loop
import GWBasic.Proofs.Text.Expression.Builtin.Mid.Protect

/-! Reload the saved source and start, allocate a fresh destination, and read the original length. -/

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

verify_text L.substringLength_4 .. L.substringLength_8
verify_text L.substringLength_16 .. L.substringLength_16

abbrev changes : List XReg := [.X3,.X22,.X21,.X20,.X19] ++ Temps.allocated

theorem init (h : Top w env shadow r loc lines last target (withFirst c i x first)
    n xs textpc%L.substringLength s m)
    (bounds : ∀ j str, (j,str) ∈ st.saved → j.toNat < st.floor)
    (pos : 0 < first) (lo : first ≤ 255) (size : count ≤ 255)
    (reg : s.get .X17 = BitVec.ofNat 64 count) (gas : Nat) :
    ∃ t u, Frame s t changes ∧ At (n+1) textpc%L.substringByte t u ∧
      Span n i x first count 0 t u.data ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+15) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨index,h₁⟩ := Calls.retrieve h
  obtain ⟨slot,h₂⟩ := Calls.retrieve h₁
  obtain ⟨older,src,top⟩ := release (st := c.stack) bounds h₂
  have small : n < 256 := by have := h.capacity;omega
  obtain ⟨a,ha,ka,xa⟩ := Calls.two h.machine (p := c.p) (Space.live top) .X19 .X20 40 slot index (gas+14)
  let q := (s.put .X19 (address i)).put .X20 (.ofNat 64 first)
  let y := q.put .X21 (q.get .X17)
  have fy : Frame s y changes := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substringLength_4 q) (gas+13)
  obtain ⟨v,d,fv,hd,idx,base,tag,_,kd,xd⟩ :=
    Temps.call hb small (dst := textpc%L.substringLength_12) (textstep%L.substringLength_8 y) (gas+2)
  have k := (Kept.upper (ka.trans kb)).trans kd
  have here := k.string older src
  have addr : v.get .X19 = address i := by
    rw [fv.reg _ (by decide)]
    simp [q,get_put]
  have read : Mem.loadBytes d.data.dmem (CPU.val d.data .X19) 1 = some [x.length.toUInt8] := by
    rw [show CPU.val d.data .X19 = address i from (hd.rep.state.data.vars .X19).trans addr]
    exact here.length
  have act := Block.byteLoad (pc := textpc%L.substringLength_12) .X22 .X19 read
  obtain ⟨e,he,ke,xe⟩ := hd.assign act (gas+1)
  let z := v.put .X22 (CPU.widen x.length.toUInt8)
  let t := z.put .X3 0
  have ft : Frame v t [.X3,.X22] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨u,last',ku,eq⟩ := he.step (textstep%L.substringLength_16 z) gas
  have all : Frame s t changes := (fy.trans (fv.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨t,u,all,last',⟨older,here.keep (ke.trans ku),small,
    (Literal.Slot.mk tag idx base).keep ft,pos,lo,size,Nat.zero_le _,by simp [Copied],
    (ft.reg _ (by decide)).trans addr,?_,?_,?_,?_⟩,
    k.trans (.upper (ke.trans ku)),xa.trans (xb.trans (xd.trans (xe.trans eq)))⟩
  · rw [ft.reg _ (by decide),fv.reg _ (by decide)];simp [q,get_put]
  · rw [ft.reg _ (by decide),fv.reg _ (by decide)];simp [q,get_put,reg]
  · simp [t,z,get_put,widen _ src.short]
  · simp [t,get_put]

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
