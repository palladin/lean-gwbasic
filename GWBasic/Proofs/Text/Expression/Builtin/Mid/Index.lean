import GWBasic.Proofs.Text.Expression.Builtin.Mid.Count

/-! Reject a zero start before requesting or evaluating a third argument. -/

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

verify_text L.substring_16 .. L.substring_20

theorem indexValue (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs) (bounds : Ordered st)
    (h : Top w env shadow r loc lines last target (withText c i x) n xs textpc%L.substring_24 s m)
    (reg : s.get .X17 = BitVec.ofNat 64 first) (lo : first ≤ 255)
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 5 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (check w fuel x first (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨l,rfl⟩ := splitGas gas 2
  obtain ⟨a,ha,ka,xa⟩ := h.machine.branch false .X17 "illegal" textpc%L.illegal (l+1)
  have top := h.move (Frame.refl (rs := [])) ha ka
  rw [xa]
  have zero : Control.ZeroBranch.take false (s.get .X17) = true ↔ first = 0 := by
    rw [reg,Control.ZeroBranch.take,ite_eq_right (by decide),beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ = 0 ↔ _
    omega
  by_cases bad : first = 0
  · rw [ite_eq_left (zero.mpr bad)] at top
    subst first
    exact top.active.fail repair .illegal pending (by unfold budget at enough;omega)
  rw [ite_eq_right (mt zero.mp bad)] at top
  have fit : (withText c i x).sp + 48 + 8 ≤ 262144 := by
    change c.p + 48 + 8 ≤ 262144
    have := c.offset
    have := c.upper
    omega
  obtain ⟨u,last',_,eq⟩ := Calls.remember top 48 .X17 (free _) fit l
  rw [reg] at last'
  rw [eq,valid (by omega)]
  exact limit repair sub pending k used bounds (by omega) lo last' depth (by omega) cont

theorem indexArg (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs (.char ',' :: xs)) (bounds : Ordered st)
    (h : Top w env shadow r loc lines last target (withText c i x) n (.char ',' :: xs) textpc%L.substring_16 s m)
    (depth : 4 * (args (.char ',' :: xs)).length + 2 ≤ fuel)
    (enough : budget st (.char ',' :: xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (second w fuel x (args (spaces xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,comma,_⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input comma
  have := comma.shorter
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨y,d,_,_,ready,step⟩ := Calls.advance h (by decide)
    (next := textpc%L.substring_20) (textstep%L.substring_16 _) j
  rw [step,parseStart]
  apply Calls.byteArgument repair sub pending _ ready (Calls.room h.room comma)
    (next := textpc%L.substring_24) (textstep%L.substring_20 _)
    (by have := h.depth;omega) (by omega) (by change budget st (spaces xs) + 722 ≤ j;omega)
  intro env' ys n' s' m' v g consumed parsed held small bound
  change budget st ys + 212 ≤ g at bound
  exact indexValue repair sub pending k ((used.trans comma).trans consumed) bounds parsed held small
    (by have := consumed.shorter;omega) (by omega) cont

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
