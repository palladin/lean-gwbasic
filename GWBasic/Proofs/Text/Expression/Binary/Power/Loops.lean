import GWBasic.Proofs.Text.Expression.Binary.Power.Run
import GWBasic.Proofs.Text.Expression.Binary.Power.Fraction

/-! Combine the two bounded loops with the reload of the original base and the final sign and scale conversion. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}


def answer (base : Spec.Power.Binary) (count bits : Nat) (neg inv : Bool) :=
  let v := whole base count ⟨2^63,0⟩
  let v := if bits = 0 then v else fraction bits 32 base v
  toSingle neg (if inv then reciprocal v else v)

variable {inv : Bool}

theorem completed (h : At n textpc%L.powerReady s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (value : Acc s acc) (fit : Fits (2^40) acc) (sign : s.get .X23 = signWord neg)
    (flag : Slot m.data (p+24) (signWord inv)) (enough : need+599 ≤ gas) :
    Run n p need gas textpc%L.powerReady s m (toSingle neg (if inv then reciprocal acc else acc)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 1
  obtain ⟨b,hb,k,eq⟩ := Calls.one h sp .X3 24 flag i
  have f : Frame s (s.put .X3 (signWord inv)) [.X3] := Frame.refl.put (by decide)
  have path := finishReal (inv := inv) fit (value.frame f) (by simp [get_put]) ((f.reg _ (by decide)).trans sign)
  exact (Run.release hb (sp.keep k) hi path (need := need) (gas := i) (by omega)).before h f (.upper k) eq

theorem fractional (h : At n textpc%L.powerFraction s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (fit : Fits 128 base) (lo : count ≤ 2^32) (small : bits < 2^32)
    (value : Acc s (whole base count ⟨2^63,0⟩)) (part : (s.get .X3).toNat = bits)
    (sign : s.get .X23 = signWord neg) (flag : Slot m.data (p+24) (signWord inv))
    (l : Slot m.data p (man base)) (r : Slot m.data (p+8) (exp base)) (enough : need+23866 ≤ gas) :
    Run n p need gas textpc%L.powerFraction s m (answer base count bits neg inv) := by
  obtain ⟨i,rfl⟩ := splitGas gas 23267
  obtain ⟨b,hb,k,eq⟩ := Calls.two h sp .X17 .X14 0 l r (i+23266)
  let v := (s.put .X17 (man base)).put .X14 (exp base)
  have f : Frame s v [.X17,.X14] := by unfold v;keep_registers
  have rhs : Factor v base := by constructor <;> simp [v,get_put]
  obtain ⟨t,fr,val,path⟩ := Fraction.run (fit.whole one count).normal fit (value.frame f) rhs
    (by rw [f.reg _ (by decide),part]) small
  obtain ⟨g,u,le,after,k',eq'⟩ := hb.walk path i
  have ft : Frame s t regs := (f.weaken (by decide)).trans (fr.weaken (by decide))
  have mem := k.trans k'
  have := sp.lower
  exact (completed after (sp.keep mem) hi val (complete fit count bits lo)
    ((fr.reg _ (by decide)).trans ((f.reg _ (by decide)).trans sign)) (flag.keep (by omega) mem) (need := need) (gas := g) (by omega)).before
    h ft (.upper mem) (eq.trans eq')

theorem loops (h : At n textpc%L.powerInteger s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (fit : Fits 128 base) (lo : count ≤ 2^32) (small : bits < 2^32)
    (init : Acc s ⟨2^63,0⟩) (rhs : Factor s base) (val : (s.get .X7).toNat = count)
    (part : (s.get .X3).toNat = bits) (sign : s.get .X23 = signWord neg)
    (flag : Slot m.data (p+24) (signWord inv)) (l : Slot m.data p (man base))
    (r : Slot m.data (p+8) (exp base)) (enough : need+24560 ≤ gas) :
    Run n p need gas textpc%L.powerInteger s m (answer base count bits neg inv) := by
  obtain ⟨i,rfl⟩ := splitGas gas 694
  obtain ⟨t,fr,acc,path⟩ := wholeLoop one.normal fit.normal init rhs val (i := 33) (by omega)
  obtain ⟨g,u,le,after,k,eq⟩ := h.walk path i
  have := sp.lower
  exact (fractional after (sp.keep k) hi fit lo small acc (by rw [fr.reg _ (by decide),part])
    ((fr.reg _ (by decide)).trans sign) (flag.keep (by omega) k) (l.keep (by omega) k)
    (r.keep (by omega) k) (need := need) (gas := g) (by omega)).before h fr (.upper k) eq

end GWBasic.Proofs.Text.Expression.Binary.Power
