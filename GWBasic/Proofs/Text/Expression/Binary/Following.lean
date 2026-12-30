import GWBasic.Proofs.Text.Expression.Binary.Combine

/-! Read an optional second comparison sign. Only the consumed
prefix pays for whitespace skipped by nextChar. -/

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


abbrev readRegs : List XReg := [.X8,.X0] ++ nextRegs

theorem followingSign (h : At n textpc%L.priority_32 s m) (valid : Tokens xs)
    (cur : Cursor last (packed xs) s) (left : s.get .X8 = CPU.widen b)
    (prio : s.get .X5 = CPU.widen (level op)) (sign : Second op b xs ys)
    (lo : need + 5 * size xs + 15 ≤ gas) :
    ∃ g t u, need + 5 * size ys ≤ g ∧ At n textpc%L.pushInfix t u ∧
      Frame s t readRegs ∧ t.get .X8 = CPU.widen (byte op) ∧ Cursor last (packed ys) t ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas 7
  obtain ⟨q,fr,path⟩ := combine (b := head xs) left cur.head prio
  obtain ⟨g,a,le,before,ka,x⟩ := h.walk path k
  unfold combinePC at before
  cases sign with
  | one single value =>
    unfold joins at single
    rw [ite_eq_right single] at before
    exact ⟨g,q,a,by omega,before,fr.weaken (by decide),(fr.reg _ (by decide)).trans (left.trans value),
      keep cur fr,ka,x⟩
  | @two c zs pair value =>
    have joined : joins op b (head (.char c::zs)) := pair
    unfold joins at joined
    rw [ite_eq_left joined] at before
    have pay : need + 5 * size (spaces zs) + Temps.skipCost zs + 1 ≤ g := by
      have := valid.tail.length
      rw [size_cons] at lo
      unfold Temps.skipCost;omega
    obtain ⟨j,rfl⟩ := splitGas g (Temps.skipCost zs + 1)
    let v := q.put .X8 (q.get .X8 + q.get .X1)
    have fv : Frame s v [.X8,.X0] := (fr.weaken (by decide)).put (by decide)
    have cv : Cursor last (c.toNat.toUInt8::packed zs) v := keep cur fv
    obtain ⟨p,atP,kp,y⟩ := before.step (textstep%L.priority_60 q) (j+Temps.skipCost zs)
    rw [BitVec.shiftLeft_zero] at atP
    have start : At n textpc%L.priority_64 v p := atP
    obtain ⟨t,u,ft,last,kt,ku,z⟩ := start.next (dst := textpc%L.pushInfix) valid.tail cv
      (textstep%L.priority_64 _) j
    rw [←Nat.add_assoc] at x
    refine ⟨j,t,u,by omega,last,(fv.weaken (by decide)).trans (ft.weaken (by decide)),?_,kt,
      ka.trans (kp.trans ku),(x.trans y).trans z⟩
    rw [ft.reg _ (by decide)]
    simp only [v,get_put,ite_true,fr.reg .X8 (by decide),fr.reg .X1 (by decide),left,cur.head]
    exact value

end Binary

end GWBasic.Proofs.Text.Expression
