import GWBasic.Proofs.Text.Expression.Builtin.Mid.Index

/-! Verify MID$ from the first separator through the return, with and without a count. -/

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

verify_text L.substring .. L.substring_8

theorem correct (repair : Correction P) : Operation P .mid := by
  intro w shadow env r loc lines last target dst st n zs xs s m v gas fuel c pending k
    sub used h val _ depth enough cont
  obtain ⟨l,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,kept,top,eq⟩ := Calls.check h 44 textpc%L.substring_8
    (textstep%L.substring _) (fun q => textstep%L.substring_4 q) l
  rw [eq]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [absent no]
    exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,_,start⟩ := h.input.punct (by decide)
  rw [start,startCall h.input.toTail.toTokens.tail input,Action.bind]
  have first := val.keep fr kept
  cases first.result with
  | num held =>
    obtain ⟨j,rfl⟩ := splitGas l 3
    obtain ⟨q,b,_,_,run,_,xb⟩ := Pointer.call top.active (dst := textpc%L.substring_12)
      (textstep%L.substring_8 t) j
    have bad : ¬(t.get .X15 == 1) = true := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right bad] at run
    rw [xb]
    exact run.fail repair .typeMismatch pending (by unfold budget at enough;omega)
  | @str x tag slot =>
    obtain ⟨j,rfl⟩ := splitGas l 7
    obtain ⟨q,b,after,ptr,src,xb⟩ := addressOf top (next := textpc%L.substring_12)
      (textstep%L.substring_8 t) tag slot (j+1)
    have guarded := protect after (first.slot _ rfl).2 src
    have fit : (retain c.stack (t.get .X17) x).sp + 40 + 8 ≤ 262144 := by
      change c.p + 40 + 8 ≤ 262144
      have := c.offset
      have := c.upper
      omega
    obtain ⟨d,hd,_,xd⟩ := Calls.remember guarded 40 .X17 (Repeat.free c 40 (by decide) (by decide)) fit j
    rw [ptr] at hd
    rw [xb,xd]
    have bounds : Ordered st := fun i str mem => (h.stack.saved i str mem).1
    exact indexArg repair sub pending k used bounds hd depth (by omega) cont

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
