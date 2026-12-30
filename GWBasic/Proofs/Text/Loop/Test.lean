import GWBasic.Proofs.Text.Loop.Direction

/-! The initial and subsequent limit tests share the same instructions. An exhausted loop at entry increments once. Exhaustion at NEXT pops the frame. -/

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

theorem special (mode : s.get .X6 = 63997 ∨ s.get .X6 = 63998 ∨ s.get .X6 = 63999) :
    ∃ t, Path 7 textpc%L.atomEnd s textpc%L.incremented t ∧ Frame s t [.X0] := by
  obtain ⟨t,path,fr⟩ := Entry.Flow.Loop.TestBranch.special mode 0
  exact ⟨t,Path.ofZero path,fr⟩

theorem test (params : Parameters c s j i kind)
    (counter : bytesAt s (slot i kind) (valueBytes (storageValue v))) (typed : v.kind = kind)
    (pos : s.get .X2 = .ofNat 64 (slot i kind)) (code : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 < 65536) (mode : Phase s initial) :
    ∃ t, Path 176 textpc%L.loopTest s (resultPC initial (Spec.pastLimit v c.bound c.stride)) t ∧
      Frame s t testRegs := by
  obtain ⟨a,step,fa,lhs,rhs,sg⟩ := operands params counter typed pos code ptr fit
  obtain ⟨b,run,fb,cmp⟩ := direction (c:=c) lhs rhs sg (typed.trans params.boundKind.symm)
    ((fa.reg _ (by decide)).trans ptr) (by omega) (params.sign.same fa.mem)
  have f : Frame s b testRegs := (fa.weaken (by decide)).trans (fb.weaken (by decide))
  have p := (f.reg .X6 (by decide)).trans mode
  obtain ⟨d,back,fd⟩ := special (s:=b) (by rw [p];cases initial <;> simp)
  obtain ⟨g,t,_,path,ft⟩ := Entry.Flow.Loop.TestBranch.result (initial:=initial)
    (done:=Spec.pastLimit v c.bound c.stride) ((fd.reg _ (by decide)).trans p)
    (by rw [fd.reg _ (by decide)];exact cmp) 0
  have final : Path 8 textpc%L.incremented d (resultPC initial (Spec.pastLimit v c.bound c.stride)) t :=
    Path.segment path (by omega) (by cases initial <;> cases Spec.pastLimit v c.bound c.stride <;> decide +kernel)
  exact ⟨t,((step.add run).add back).add final,f.trans ((fd.trans ft).weaken (by decide))⟩

end GWBasic.Proofs.Text.Loop
