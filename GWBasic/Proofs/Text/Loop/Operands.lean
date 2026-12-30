import GWBasic.Proofs.Text.Loop.Read

/-! Both reads in loopTest use the counter bank width. Integer operands have no stored exponent, so the machine clears both exponent registers. -/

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

open Entry.Flow.Loop.TestBranch.Operands hiding exec more
open Entry.Arithmetic (Second)
open Entry.Arithmetic.Comparison (Right)

theorem operands (params : Parameters c s j i kind)
    (counter : bytesAt s (slot i kind) (valueBytes (storageValue v))) (typed : v.kind = kind)
    (pos : s.get .X2 = .ofNat 64 (slot i kind)) (code : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 < 65536) :
    ∃ t, Path 129 textpc%L.loopTest s textpc%L.loopDirection t ∧
      Frame s t operandsRegs ∧ Second t (raw v) v.negative ∧
      Right t (raw c.bound) ∧ t.get .X23 = signWord c.bound.negative := by
  let a := s.put .X19 (s.get .X2)
  have fa : Frame s a [.X19] := Frame.refl.put (by decide)
  obtain ⟨b,first,fb,val⟩ := read (s:=a) (v:=v) (j:=slot i kind)
    (by simp [a,get_put,pos]) (by rw [typed,fa.reg _ (by decide),code]) (counter.same fa.mem)
    (by rw [typed];have := Entry.Flow.Assignment.slotBound i kind;omega) textpc%L.loopTest_8
  let u := (((b.put .X3 (b.get .X23)).put .X7 (b.get .X14)).put .X16 (b.get .X17)).put .X19 (b.get .X8+8)
  have fu : Frame b u [.X3,.X7,.X16,.X19] := by unfold u;keep_registers
  have all : Frame s u operandsRegs :=
    ((fa.weaken (by decide)).trans (fb.weaken (by decide))).trans (fu.weaken (by decide))
  have addr : u.get .X19 = .ofNat 64 (j+8) := by
    simp [u,get_put,fb.reg _ (by decide : XReg.X8 ∉ scalarRegs),
      fa.reg _ (by decide : XReg.X8 ∉ [XReg.X19]),ptr,BitVec.ofNat_add]
  obtain ⟨d,second,fd,held⟩ := read (v:=c.bound) addr
    (by rw [fu.reg _ (by decide),val.width_eq,typed,params.boundKind])
    (params.bound.same all.mem) (by have := Entry.Packed.size_le c.bound.kind;omega) textpc%L.loopTest_28
  obtain ⟨p,t,spare,third,ft,sg,rhs,sign⟩ := beforeTest (w:=v) held
    (params.boundKind.trans typed.symm)
    (by rw [fd.reg _ (by decide)];simp [u,get_put,val.1])
    (by rw [fd.reg _ (by decide)];simp [u,get_put,heldMan val])
    (fun ne => by rw [fd.reg _ (by decide)];simp [u,get_put,heldExpo val ne]) 0
  refine ⟨t,?_,(all.trans (fd.weaken (by decide))).trans (ft.weaken (by decide)),sg,rhs,sign⟩
  have one := (steps% L.loopTest .. L.loopTest_4 from s).add first
  have two := steps% L.loopTest_8 .. L.loopTest_24 from b
  simp only [get_put,ite_false,reduceCtorEq] at two
  have last : Path 4 textpc%L.loopTest_28 d textpc%L.loopDirection t :=
    Path.segment third (by omega)
  exact ((one.add (two.add second)).add last)

end GWBasic.Proofs.Text.Loop
