import GWBasic.Proofs.Text.Loop.Increment

/-! Reload the saved start only after the entire FOR header and its NEXT have been checked. -/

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
open Entry.Flow.Loop (addRegs parametersWrite ordinary add post)
open Entry.Scan.Extended (region)
open Entry.Scan.Extended.Arithmetic (Done)
open Entry.Arithmetic (Other)
open Entry.Flow.Loop.TestBranch (Phase resultPC)
open Entry.Flow.Loop (testRegs leave update)
open Entry.Flow.Assignment (name)
open Assignment (bank)
variable {pending : Spec.Pending}
open Entry.Flow.Loop (arguments)
variable {body : Code}


verify_text L.initCounter .. L.initCounter_32

theorem loadStart (params : Parameters c s j i kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 ≤ 496)
    (stored : bytesAt s 880 (valueBytes (storageValue v))) (typed : v.kind = kind) :
    ∃ t, Path 64 textpc%L.initCounter s textpc%L.initCounter_20 t ∧
      Frame s t (.X15 :: scalarRegs) ∧ Holds t v := by
  let a := (((s.put .X0 (.ofNat 64 (j+1))).put .X27 (.ofNat 64 (j+1))).put .X15
    (width kind)).put .X19 880
  have fa : Frame s a [.X0,.X27,.X15,.X19] := by unfold a;keep_registers
  obtain ⟨t,path,ft,out⟩ := read (v:=v) (s:=a) (j:=880)
    (by simp [a,get_put]) (by simp [a,get_put,typed]) (stored.same fa.mem)
    (by have := Entry.Packed.size_le v.kind;omega) textpc%L.initCounter_20
  have one : s.get .X8+1 = .ofNat 64 (j+1) := by rw [ptr,BitVec.ofNat_add];rfl
  have w : CPU.widen (Entry.Packed.bytes kind).toUInt8 = width kind := by cases kind <;> rfl
  have first := steps% L.initCounter .. L.initCounter_16 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,one,Entry.read_put,
    small_mask (by omega : j+1 < 65536),(bytesAt.cons.mp params.width).1,w] at first
  exact ⟨t,first.add path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),out⟩

end GWBasic.Proofs.Text.Loop
