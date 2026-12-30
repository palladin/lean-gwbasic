import GWBasic.Proofs.Text.Loop.Operands

/-! Positive and zero strides select greater-than. A negative stride selects less-than. The comparison returns to the loop via the value in X6. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry.Packed (Holds width signWord)
open Entry.Flow.Loop (raw rawBound rawOrder heldMan heldExpo keepParams scalarRegs operandsRegs)
open Expression (Path extendStep)
variable {v value : Value} {j : Nat} {initial : Bool}
open Entry.Flow.Loop (relation directionRegs testRegs)
open Entry.Flow.Loop.TestBranch (Phase resultPC)
open Entry.Arithmetic (Second)
open Entry.Arithmetic.Comparison (Right)

theorem direction (lhs : Second s (raw v) v.negative) (rhs : Right s (raw c.bound))
    (sg : s.get .X23 = signWord c.bound.negative) (same : v.kind = c.bound.kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+15 < 65536)
    (byte : bytesAt s (j+15) [if c.stride.negative then 1 else 0]) :
    ∃ t, Path 32 textpc%L.loopDirection s textpc%L.atomReady t ∧
      Frame s t directionRegs ∧ (t.get .X17 = 0 ↔ Spec.pastLimit v c.bound c.stride = false) := by
  obtain ⟨k,a,_,step,fr,tag⟩ := Entry.Flow.Loop.TestBranch.select (v:=c.stride) ptr fit byte 0
  have first : Path 8 textpc%L.loopDirection s textpc%L.compareValues a := Path.segment step (by omega)
  have x : Entry.Scan.Extended.Arithmetic.Second a (raw v) v.negative :=
    ⟨(fr.reg _ (by decide)).trans lhs.sign,(fr.reg _ (by decide)).trans lhs.expo,
     by rw [fr.reg _ (by decide),lhs.man]⟩
  have y : Entry.Scan.Extended.Arithmetic.Comparison.Right a (raw c.bound) :=
    ⟨(fr.reg _ (by decide)).trans rhs.exponent,by rw [fr.reg _ (by decide),rhs.mantissa]⟩
  have answer : Entry.Scan.Extended.Arithmetic.Comparison.Decision a
      (Entry.Scan.Extended.exec 24 textpc%L.compareValues a) 0
      ((relation c.stride).holds (rawOrder v c.bound)) :=
    Entry.Scan.Extended.Arithmetic.Comparison.compareRaw x y ((fr.reg _ (by decide)).trans sg)
      (rawBound _) (rawBound _) tag (by decide)
  have cond : (relation c.stride).holds (rawOrder v c.bound) = Spec.pastLimit v c.bound c.stride := by
    rw [Entry.Flow.Loop.order _ _ same,Spec.pastLimit,relation]
    split <;> rfl
  rw [cond] at answer
  cases answer with
  | @ok g t left ft val run =>
    have second : Path 24 textpc%L.compareValues a textpc%L.atomReady t := Path.segment run (by omega)
    refine ⟨t,first.add second,(fr.weaken (by decide)).trans (ft.weaken (by decide)),?_⟩
    rw [← BitVec.toNat_inj,val.2.2]
    cases Spec.pastLimit v c.bound c.stride <;> decide

end GWBasic.Proofs.Text.Loop
