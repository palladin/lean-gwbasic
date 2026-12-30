import GWBasic.Proofs.Text.Expression.Builtin.Mid.Source

/-! A second comma selects another byteArgument call. Otherwise the register already contains the default 255. -/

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

verify_text L.substring_32 .. L.substring_48

theorem limit (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs) (bounds : Ordered st) (pos : 0 < first) (lo : first ≤ 255)
    (h : Top w env shadow r loc lines last target (withFirst c i x first) n xs textpc%L.substring_32 s m)
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 3 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (ending w fuel x first (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨l,rfl⟩ := splitGas gas 3
  let q := s.put .X17 255
  let t := Entry.compared q .X1 44
  have fr : Frame s t [.X17] := (Frame.refl.put (by decide)).cmp
  have test : (!t.equal) = true ↔ head xs ≠ 44 := by
    have ch : q.get .X1 = CPU.widen (head xs) := by
      rw [show q.get .X1 = s.get .X1 by simp [q,get_put]];exact h.cursor.head
    simp only [t,Entry.compared_eq,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (show CPU.widen (head xs) = CPU.widen 44 ↔ head xs = 44 from Entry.Scan.byte_eq)
  obtain ⟨a,ha,ka,xa⟩ := h.machine.step (textstep%L.substring_32 s) (l+2)
  obtain ⟨b,hb,kb,xb⟩ := ha.step (textstep%L.substring_36 q) (l+1)
  obtain ⟨u,last',ku,eq⟩ := hb.step (textstep%L.substring_40 t) l
  have top := h.move fr last' ((ka.trans kb).trans ku)
  rw [xa,xb,eq]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_left (test.mpr ok)] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [noCount no]
    exact finishCall repair pending k used top bounds pos lo (Nat.le_refl _) (by simp [t,q,Entry.get_compared,get_put])
      (by omega) cont
  rw [ite_eq_right (by rw [test];exact not_not_intro ok)] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,comma,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input comma
  have := comma.shorter
  obtain ⟨j,rfl⟩ := splitGas l (skipCost ts)
  obtain ⟨y,d,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next := textpc%L.substring_48) (textstep%L.substring_44 _) j
  rw [step,start,third h.input.toTail.toTokens.tail input]
  apply Calls.byteArgument repair sub pending _ ready (Calls.room h.room comma)
    (next := textpc%L.substringLength) (textstep%L.substring_48 _)
    (by have := h.depth;omega) (by omega) (by change budget st (spaces ts) + 722 ≤ j;omega)
  intro env' ys n' s' m' v g consumed parsed held small bound
  change budget st ys + 212 ≤ g at bound
  exact finishCall repair pending k ((used.trans comma).trans consumed) parsed bounds pos lo small held
    (by omega) cont

end Mid

end Builtin

end GWBasic.Proofs.Text.Expression
