import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Times
import GWBasic.Proofs.Text.Expression.Scanned

/-! Check the rounded exponent before returning through X8. The saturated result keeps the product sign. -/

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
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)

namespace Integer

open Spec.MBF.Product (guardBits normalize multiply)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (compared_lt get_tested tested_eq)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}


theorem checked (h : At n textpc%L.roundedFinish_12 s m)
    (num : Number .single (v.rounded .single true) s)
    (sign : s.get .X23 = signWord neg) (norm : Entry.Packed.Normal .single v.m)
    (pos : 0 < v.e) (hi : v.e ≤ 382)
    (link : CPU.returnPC s .X8 = dst) (valid : addressOK ImageIndex.codeSize dst)
    (enough : need+3 ≤ gas) :
    Times n need gas textpc%L.roundedFinish_12 dst s m neg (Spec.MBF.finish .single neg v) := by
  obtain ⟨good,lower,upper⟩ := Entry.Packed.Rounding.rounded_normal (x := v) norm true
  have expo : (s.get .X14).toNat = (v.rounded .single true).e.toNat := by
    rw [num.exponent,BitVec.toNat_ofInt];omega
  have cond : (256:Word) ≤ s.get .X14 ↔ (v.rounded .single true).e > 255 := by
    rw [BitVec.le_def,expo,show (256:Word).toNat = 256 from rfl];omega
  have q := steps% L.roundedFinish_12 .. L.roundedFinish_16 from s
  simp only [compared_ge,decide_eq_true_eq,cond] at q
  have f : Frame s (compared s .X14 256) [] := Frame.refl.cmp
  rw [Spec.MBF.finish]
  dsimp only
  by_cases over : (v.rounded .single true).e > 255
  · rw [ite_eq_left over] at q ⊢
    exact Times.path h f q (.overflow num.code sign) (by omega)
  rw [ite_eq_right over] at q ⊢
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk q i
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨b,hb,k',eq'⟩ := returnLink hu link j valid
  have packed := Entry.Conversion.single_pack (x := v.rounded .single true) good (by omega) (by omega)
    (Entry.Scan.Extended.Arithmetic.aligned (x := v) norm) neg
  exact ⟨h,_,_,_,_,by omega,f.weaken (by decide),hb,k.trans k',
    .ok (packed.2 _ (num.frame f) sign) rfl (fun hn => packed.1.trans hn),eq.trans eq'⟩

theorem rounded (h : At n textpc%L.roundedFinish_4 s m)
    (num : Number .single v s) (sign : s.get .X23 = signWord neg)
    (norm : Entry.Packed.Normal .single v.m) (pos : 0 < v.e) (hi : v.e ≤ 382)
    (link : CPU.returnPC s .X30 = dst) (valid : addressOK ImageIndex.codeSize dst)
    (enough : need+33 ≤ gas) :
    Times n need gas textpc%L.roundedFinish_4 dst s m neg (Spec.MBF.finish .single neg v) := by
  obtain ⟨i,rfl⟩ := splitGas gas 30
  have p := steps% L.roundedFinish_4 .. L.roundedFinish_8 from s
  let z := (s.put .X8 (s.get .X30)).put .X30 textpc%L.roundedFinish_12
  have f : Frame s z [.X8,.X30] := by unfold z;keep_registers
  obtain ⟨g,b,le,hb,k,eq⟩ := h.walk p (i+28)
  obtain ⟨j,rfl⟩ := splitGas g 28
  obtain ⟨g',t,le',ft,res,run⟩ := Entry.Scan.Extended.Packed.Rounding.round (num.frame f) norm true j
  rw [show CPU.returnPC z .X30 = textpc%L.roundedFinish_12 by simp [z,CPU.returnPC,get_put];rfl] at run
  obtain ⟨u,hu,k',eq'⟩ := scanned hb (Entry.Scan.Extended.segment_exec run)
  have frame : Frame s t [.X0,.X8,.X14,.X17,.X19,.X20,.X21,.X22,.X30] :=
    (f.weaken (by decide)).trans (ft.weaken (by decide))
  have ret : CPU.returnPC t .X8 = dst := by
    rw [CPU.returnPC,ft.reg _ (by decide)]
    simp [z,get_put];exact link
  exact (checked hu res ((frame.reg _ (by decide)).trans sign) norm pos hi ret valid
    (need := need) (gas := g') (by omega)).before h frame (k.trans k') (eq.trans eq')

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
