import GWBasic.Proofs.Text.Expression.Next
import GWBasic.Proofs.Text.Expression.Token

/-! Primary dispatch for every possible leading byte. In particular
SPC goes straight to syntax without evaluating an argument. -/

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

open Temps (At)
open Control.Path (exec more exactSteps)
open Interactive.Entry hiding exec more

namespace Primary

verify_text L.primary .. L.primary
verify_text L.readPrimary .. L.readPrimary_76

def Kind.entryPC : Kind → Int64
  | .literal => textpc%L.literalString
  | .variable => textpc%L.readVariable
  | .key => textpc%L.keyFunction
  | .call => textpc%L.callFunction
  | .number => textpc%L.numericPrimary
  | .invalid => textpc%L.syntax

private def tests : List Test.Case :=
  [⟨.eq,209,textpc%L.keyFunction⟩,⟨.eq,210,textpc%L.syntax⟩,
   ⟨.lt,200,textpc%L.numericPrimary⟩,⟨.ge,214,textpc%L.syntax⟩,
   ⟨.eq,204,textpc%L.syntax⟩,⟨.eq,205,textpc%L.syntax⟩,⟨.eq,207,textpc%L.syntax⟩]

private theorem checks : Test.Checks exec .X1 textpc%L.readPrimary_76 textpc%L.readPrimary_20 tests := by
  text_chain L.readPrimary_20 to L.readPrimary_76

private theorem target : ∀ b : UInt8, b ≠ 34 → ¬(65 ≤ b.toNat ∧ b.toNat ≤ 90) →
    Test.select textpc%L.readPrimary_76 (CPU.widen b) tests =
      if kind b = .call then textpc%L.readPrimary_76 else (kind b).entryPC := by decide +kernel

theorem dispatch {b : UInt8} (h : At n textpc%L.primary s m) (ch : s.get .X1 = CPU.widen b)
    (gas : Nat) :
    ∃ k t u, gas ≤ k ∧ Frame s t [.X0] ∧ At n (kind b).entryPC t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+21) (.running none m) = Console.cycle .terminal k (.running none u) := by
  let a := compared s .X1 34
  have cmp : a.equal = true ↔ b = 34 := by
    unfold a
    rw [compared_eq,beq_iff_eq,ch]
    exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 34 ↔ b = 34) _
  obtain ⟨v,h1,k1,x1⟩ := h.step (textstep%L.primary s) (gas+20)
  obtain ⟨p,h2,k2,x2⟩ := h1.step (textstep%L.readPrimary s) (gas+19)
  obtain ⟨z,h3,k3,x3⟩ := h2.step (textstep%L.readPrimary_4 a) (gas+18)
  have keep := (k1.trans k2).trans k3
  have seq := (x1.trans x2).trans x3
  by_cases quote : b = 34
  · rw [ite_eq_left (cmp.mpr quote)] at h3
    subst b
    exact ⟨gas+18,a,z,by omega,Frame.refl.cmp,h3,keep,seq⟩
  rw [ite_eq_right (mt cmp.mp quote)] at h3
  let c := a.put .X0 (a.get .X1 - 65)
  let d := compared c .X0 26
  have fr : Frame s d [.X0] := ((Frame.refl.cmp).put (by decide)).cmp
  have letter : (!d.ge) = true ↔ 65 ≤ b.toNat ∧ b.toNat ≤ 90 := by
    unfold d
    rw [compared_ge,show c.get .X0 = CPU.widen b - 65 by
      unfold c;rw [get_put,ite_eq_left rfl,show a.get .X1 = s.get .X1 from rfl,ch]]
    exact (by decide +kernel : ∀ b : UInt8, (!decide (26 ≤ CPU.widen b - 65)) = true ↔
      65 ≤ b.toNat ∧ b.toNat ≤ 90) _
  obtain ⟨v,h4,k4,x4⟩ := h3.step (textstep%L.readPrimary_8 a) (gas+17)
  obtain ⟨p,h5,k5,x5⟩ := h4.step (textstep%L.readPrimary_12 c) (gas+16)
  obtain ⟨y,h6,k6,x6⟩ := h5.step (textstep%L.readPrimary_16 d) (gas+15)
  have kept := ((keep.trans k4).trans k5).trans k6
  have same := ((seq.trans x4).trans x5).trans x6
  by_cases alpha : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · rw [ite_eq_left (letter.mpr alpha)] at h6
    rw [kind,ite_eq_right quote,ite_eq_left alpha]
    exact ⟨gas+15,d,y,by omega,fr,h6,kept,same⟩
  rw [ite_eq_right (mt letter.mp alpha)] at h6
  obtain ⟨cost,t,le,ft,path⟩ := exactSteps checks d
  rw [fr.reg _ (by decide),ch,target b quote alpha] at path
  have pay : cost ≤ 14 := le
  let j := gas+15-cost
  obtain ⟨u,last,k7,x7⟩ := h6.path path j
  rw [show j+cost = gas+15 by unfold j;omega] at x7
  have all : Frame s t [.X0] := fr.trans (ft.weaken (by decide))
  by_cases call : kind b = .call
  · rw [ite_eq_left call] at last
    obtain ⟨q,done,k8,x8⟩ := last.step (textstep%L.readPrimary_76 t) (j-1)
    rw [show j-1+1 = j by unfold j;omega] at x8
    rw [call]
    exact ⟨j-1,t,q,by unfold j;omega,all,done,(kept.trans k7).trans k8,(same.trans x7).trans x8⟩
  · rw [ite_eq_right call] at last
    exact ⟨j,t,u,by unfold j;omega,all,last,kept.trans k7,same.trans x7⟩

end Primary

end GWBasic.Proofs.Text.Expression
