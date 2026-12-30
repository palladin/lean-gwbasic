import GWBasic.Proofs.Text.Expression.Calls.Frame
import GWBasic.Proofs.Text.Expression.Calls.Argument

/-! Recover protected operands and frame slots when returning to a caller with a higher stack pointer. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor)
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

namespace Calls
open Interactive.Entry (Scratch get_write)
variable {next : Int64} {rs : List XReg}


variable {p cost : Nat} {slots : List (Nat × Word)} {e : MachineData}

theorem restore (live : (frame st p slots cost).Live n (s.put .X6 (.ofNat 64 (64000+st.bytes.length))) d)
    (bounds : ∀ i value, (i,value) ∈ st.slots → st.sp ≤ i)
    (sp : Space e st.sp) (k : Preserved st.sp d e) (mem : t.mem = s.mem)
    (top : t.get .X6 = .ofNat 64 (64000+st.bytes.length)) : st.Live n t e := by
  refine ⟨live.bytes.same mem,top,live.floor,?_,k.frames ⟨sp.lower,sp.upper,sp.aligned,?_⟩⟩
  · intro i str h
    obtain ⟨lo,slot⟩ := live.saved i str h
    exact ⟨lo,k.string slot⟩
  · intro i v h
    exact ⟨bounds i v h,(live.native.saved i v (List.mem_append_right _ h)).2⟩

theorem Preserved.valueAt (k : Preserved p d e) (val : ValueAt a n s d v) (fr : Frame s t rs)
    (same : ∀ r ∈ [XReg.X23,.X15,.X14,.X17], r ∉ rs := by decide) :
    ValueAt a n t e v := by
  refine ⟨?_,fun str eq => ?_⟩
  · cases val.result with
    | num held => exact .num (held.frame fr same)
    | str tag slot =>
      apply Returned.str ((fr.reg _ (same _ (by decide))).trans tag)
      rw [fr.reg _ (same _ (by decide))]
      exact k.string slot
  · rw [fr.reg _ (same _ (by decide))]
    exact val.slot str eq

end GWBasic.Proofs.Text.Expression.Calls
