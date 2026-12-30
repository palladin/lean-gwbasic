import GWBasic.Proofs.Text.Expression.Binary.Following

/-! Consume the operator at X4 and reach the two final stores with
X8 holding its code and X5 still holding the priority. -/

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

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


set_option maxRecDepth 4096 in
theorem operator (h : At n textpc%L.priority_24 s m) (valid : Tokens xs)
    (cur : Cursor last (packed xs) s) (prio : s.get .X5 = CPU.widen (level op))
    (symbols : Symbols op xs ys) (lo : need + 5 * size xs + 23 ≤ gas) :
    ∃ g t u, need + 5 * size ys ≤ g ∧ At n textpc%L.pushInfix t u ∧
      Frame s t readRegs ∧ t.get .X8 = CPU.widen (byte op) ∧ Cursor last (packed ys) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  cases symbols with
  | @first x xs ys one _ sign =>
    have pay : need + 5 * size (spaces xs) + 15 + Temps.skipCost xs + 1 ≤ gas := by
      have := valid.tail.length
      rw [size_cons,one] at lo
      unfold Temps.skipCost;omega
    have split : packed (x::xs) = tag x :: packed xs := by
      have eq : tokenBytes x = [tag x] := by
        unfold tag
        generalize tokenBytes x = ts at one ⊢
        cases ts with
        | nil => contradiction
        | cons a ts =>
          rw [List.length_cons] at one
          have : ts = [] := by apply List.length_eq_zero_iff.mp;omega
          subst ts;rfl
      simp [packed,eq]
    rw [split] at cur
    let a := s.put .X8 (s.get .X1)
    have fa : Frame s a [.X8] := Frame.refl.put (by decide)
    obtain ⟨j,rfl⟩ := splitGas gas (Temps.skipCost xs + 1)
    obtain ⟨p,atP,kp,firstStep⟩ := h.step (textstep%L.priority_24 s) (j+Temps.skipCost xs)
    obtain ⟨q,d,fq,before,look,kd,y⟩ := atP.next (dst := textpc%L.priority_32)
      valid.tail (keep cur fa) (textstep%L.priority_28 _) j
    have fr : Frame s q readRegs := (fa.weaken (by decide)).trans (fq.weaken (by decide))
    have left : q.get .X8 = CPU.widen (tag x) := by
      rw [fq.reg _ (by decide)]
      exact (show a.get .X8 = s.get .X1 by simp [a,get_put]).trans cur.head
    obtain ⟨g,t,u,le,last,ft,tag,ptr,ku,z⟩ := followingSign (need := need) (gas := j) before valid.tail.rest
      look left ((fr.reg _ (by decide)).trans prio) sign (by omega)
    rw [←Nat.add_assoc]
    exact ⟨g,t,u,le,last,fr.trans ft,tag,ptr,kp.trans (kd.trans ku),(firstStep.trans y).trans z⟩

end Binary

end GWBasic.Proofs.Text.Expression
