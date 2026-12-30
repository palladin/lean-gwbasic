import GWBasic.Proofs.Text.Expression.Binary.Power.Nonzero

/-! Handle an exponent of zero, zero raised to a negative exponent, and a negative base with a fractional exponent. -/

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


theorem unit (h : At n textpc%L.powerOne s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (tag : s.get .X15 = 4) (enough : need+6 ≤ gas) :
    Run n p need gas textpc%L.powerOne s m (.ok (Value.fromInteger .single 1)) := by
  have path := steps% L.powerOne_4 .. L.powerOne_20 from s
  apply Run.release h sp hi (cost := 5) _ enough
  refine ⟨_,_,?_,path,.ok ?_⟩
  · keep_registers
  exact ⟨by simp [get_put];rfl,by simp [get_put];exact tag,by simp [get_put];rfl,by simp [get_put];rfl⟩

theorem invalid (h : At n textpc%L.powerIllegal s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (enough : need+2 ≤ gas) :
    Run n p need gas textpc%L.powerIllegal s m (.error .illegal) :=
  Run.release h sp hi (cost := 1) ⟨_,_,.refl,.step (textstep%L.powerIllegal_4 _),.illegal⟩ enough

theorem emptyPath (sign : s.get .X20 = signWord neg) :
    Concludes 5 textpc%L.powerBase_16 s (if neg then Spec.divZero .single false else .ok (.zero .single)) := by
  have q := steps% L.powerBase_16 .. L.powerBase_24 from s
  simp only [get_put,reduceCtorEq,ite_false,sign] at q
  cases neg
  · have path := extendStep q (textstep%L.powerBase_28 _)
    refine ⟨_,_,?_,path.extend (by decide),.zero ?_⟩
    · keep_registers
    simp [get_put]
  · have path := extendStep (extendStep q (textstep%L.zeroPowerNegative _)) (textstep%L.zeroPowerNegative_4 _)
    refine ⟨_,_,?_,path,.divide ?_ ?_⟩
    · keep_registers
    all_goals simp [get_put]

theorem empty (h : At n textpc%L.powerBase_8 s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (flag : Slot m.data (p+24) (signWord neg)) (enough : need+7 ≤ gas) :
    Run n p need gas textpc%L.powerBase_8 s m
      (if neg then Spec.divZero .single false else .ok (.zero .single)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 1
  obtain ⟨b,hb,k,eq⟩ := Calls.one h sp .X20 24 flag i
  have fr : Frame s (s.put .X20 (signWord neg)) [.X20] := Frame.refl.put (by decide)
  have path := emptyPath (s := s.put .X20 (signWord neg)) (neg := neg) (by simp [get_put])
  exact (Run.release hb (sp.keep k) hi path (need := need) (gas := i) (by omega)).before h fr (.upper k) eq

end GWBasic.Proofs.Text.Expression.Binary.Power
