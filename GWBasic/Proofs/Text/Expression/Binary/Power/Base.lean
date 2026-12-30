import GWBasic.Proofs.Text.Expression.Binary.Power.Special

/-! Reload the base and distinguish a genuine zero before starting the repeated squaring loop. -/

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
open Spec.MBF (Magnitude)
variable {v : Magnitude}


structure FrameData (d : MachineData) (p : Nat) (x : Value) (inv : Bool) : Prop where
  mant : Slot d p (BitVec.ofNat 64 (magnitude x).m)
  expo : Slot d (p+8) (BitVec.ofInt 64 (magnitude x).e)
  sign : Slot d (p+16) (signWord x.negative)
  flag : Slot d (p+24) (signWord inv)

theorem FrameData.keep {inv : Bool} (h : FrameData d p x inv) (lo : 196608 ≤ p) (hi : p+32 ≤ 262144)
    (k : CPU.PreservesUpper d e) : FrameData e p x inv :=
  ⟨h.mant.keep (by omega) k,h.expo.keep (by omega) k,h.sign.keep (by omega) k,h.flag.keep hi k⟩

def compute (x y : Value) : Evaluation Value :=
  if (magnitude x).m == 0 then
    if y.negative then Spec.divZero .single false else .ok (.zero .single)
  else answer (factorOf (magnitude x)) (clipped (magnitude y)) (lowBits (magnitude y))
    (x.negative && natural (magnitude y) % 2 == 1) y.negative

theorem useBase (h : At n textpc%L.powerBase s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (saved : FrameData m.data p x y.negative) (ok : Storable .single (magnitude x))
    (valid : Storable .single (magnitude y)) (pos : (magnitude y).m ≠ 0)
    (sign : s.get .X23 = signWord x.negative) (parts : Parts s (magnitude y))
    (enough : need+24569 ≤ gas) : Run n p need gas textpc%L.powerBase s m (compute x y) := by
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨b,hb,k,eq⟩ := Calls.two h sp .X17 .X14 0 saved.mant saved.expo (i+1)
  let t := (s.put .X17 (.ofNat 64 (magnitude x).m)).put .X14 (.ofInt 64 (magnitude x).e)
  have f : Frame s t [.X17,.X14] := by unfold t;keep_registers
  have mant : (t.get .X17).toNat = (magnitude x).m := by
    have le : (magnitude x).m < 2^64 := by
      rcases ok with z | ⟨norm,_,_⟩
      · rw [z];decide
      exact norm.fits
    simp [t,get_put,Nat.mod_eq_of_lt le]
  have z : (t.get .X17 != 0) = true ↔ (magnitude x).m ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,mant];rfl
  obtain ⟨c,hc,k',eq'⟩ := hb.step (textstep%L.powerBase_4 t) i
  have kept := k.trans k'
  have flag := saved.flag.keep hi kept (by have := sp.lower;omega)
  simp only [z] at hc
  simp only [compute,beq_iff_eq]
  by_cases zero : (magnitude x).m = 0
  · rw [ite_eq_right (fun k => k zero)] at hc
    rw [ite_eq_left zero]
    exact (empty hc (sp.keep kept) hi flag (need := need) (gas := i) (by omega)).before
      h f (.upper kept) (eq.trans eq')
  rw [ite_eq_left zero] at hc
  rw [ite_eq_right zero]
  exact (initial hc (sp.keep kept) hi ok zero valid pos mant (by simp [t,get_put])
    ((f.reg _ (by decide)).trans sign)
    (by rw [f.reg _ (by decide),parts.count]) (by rw [f.reg _ (by decide),parts.bits])
    flag (need := need) (gas := i) (by omega)).before h f (.upper kept) (eq.trans eq')

end GWBasic.Proofs.Text.Expression.Binary.Power
