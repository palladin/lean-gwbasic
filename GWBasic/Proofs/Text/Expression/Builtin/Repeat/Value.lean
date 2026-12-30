import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Loop
import GWBasic.Proofs.Text.Expression.Calls.Remember

/-! Load the count after allocation and package the filled slot as a value. -/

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


namespace Repeat

open Temps (ptr start position plus)
open High (HasByte writeByte)
variable {j count : Nat} {ch : Char} {e : MachineData}

verify_text L.fillText .. L.fillText

abbrev withCount (c : Context st dst .string) (count : Nat) :=
  Calls.localWord c.stack 40 (.ofNat 64 count)

theorem write {c : Context st dst .string}
    (h : Top w env shadow r loc lines last target (withCount c count) n xs textpc%L.fillText s m)
    (len : count ≤ 255) (byte : ch.toNat ≤ 255) (reg : CPU.byte (s.get .X19) = ch.toNat.toUInt8)
    (gas : Nat) :
    ∃ t u, Waiting w env shadow r loc lines last c (n+1) xs textpc%L.functionDone t u ∧
      ValueAt st.floor (n+1) t u.data (.str (String.ofList (List.replicate count ch))) ∧
      Console.cycle .terminal (gas+4*count+14) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have small : n < 256 := by have := h.capacity;omega
  let g := gas+4*count+1
  obtain ⟨q,a,fa,ha,idx,pos,tag,_,ka,xa⟩ :=
    Temps.call h.machine small (dst := textpc%L.fillText_4) (textstep%L.fillText s) (g+2)
  have before := (Calls.retrieve h).2
  have wait := Waiting.ofTop before fa ha ka (by omega) (by omega)
  have countAt : Slot a.data (c.p+40) (.ofNat 64 count) :=
    ((h.stack.native.keep ka).saved (c.p+40) (.ofNat 64 count) List.mem_cons_self).2.2
  obtain ⟨b,hb,kb,xb⟩ := Calls.one ha wait.space .X20 40 countAt (g+1)
  let d := q.put .X20 (.ofNat 64 count)
  have fb : Frame q d [.X20] := Frame.refl.put (by decide)
  have size : d.get .X20 = .ofNat 64 count := by simp [d,get_put]
  have low : CPU.byte (d.get .X20) = count.toUInt8 := by
    rw [size,←widen _ (by omega)]
    exact (by decide +kernel : ∀ b : UInt8, CPU.byte (CPU.widen b) = b) _
  have addr := (fb.reg _ (by decide)).trans pos
  obtain ⟨e,he,length,ke,_,xe⟩ := hb.field small (j := 0) (by decide) addr .X20 low g
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at length
  have fill : Fill e.data n count count ch := ⟨small,by omega,Nat.le_refl _,length,fun _ _ _ => by omega⟩
  have data : CPU.byte (d.get .X19) = ch.toNat.toUInt8 := by
    rw [fb.reg _ (by decide),fa.reg _ (by decide),reg]
  obtain ⟨t,u,ft,last',result,kt,xt⟩ := loop he addr data fill size gas
  have all : Frame s t (.X20 :: Temps.allocated) :=
    (fa.weaken (by decide)).trans ((fb.trans ft).weaken (by decide))
  have slot := (Literal.Slot.keep (Literal.Slot.mk tag idx pos) (fb.trans ft))
  have returned : Returned t u.data (.str (String.ofList (List.replicate count ch))) := by
    apply Returned.str slot.tag
    rw [slot.idx]
    exact result.result byte
  refine ⟨t,u,Waiting.ofTop before all last' (((ka.trans (.upper kb)).trans ke).trans kt)
    (by omega) (by omega),⟨returned,?_⟩,xa.trans (xb.trans (xe.trans xt))⟩
  intro _ _
  have : st.floor ≤ n := before.stack.floor
  rw [slot.idx,BitVec.toNat_ofNat];omega

end Repeat

end Builtin

end GWBasic.Proofs.Text.Expression
