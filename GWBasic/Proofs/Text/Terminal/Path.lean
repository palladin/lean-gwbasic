import GWBasic.Proofs.Text.Terminal.Ending

/-! Conditional instructions at a complete statement leave the continuation intact. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame located)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code)
open Statement (Fragment)
open Control.Path (exec reach)
open Interactive.Entry.Test (Case Checks)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line} {gas i j last : Nat} {b : UInt8}
  {xs : Code} {r : Fragment} {reg : XReg} {vs : Args} {rs : List XReg}

theorem Loaded.keep (buf : Loaded s vs) (fr : Frame s t rs)
    (first : XReg.X3 ∉ rs := by decide) (second : XReg.X5 ∉ rs := by decide)
    (third : XReg.X7 ∉ rs := by decide) : Loaded t vs :=
  ⟨buf.small,(fr.reg _ first).trans buf.first,(fr.reg _ second).trans buf.second,
    (fr.reg _ third).trans buf.third⟩

theorem word_eq (lo : i ≤ 256) (hi : j ≤ 256) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 j) = true ↔ i = j := by
  rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem word_le (lo : i ≤ 256) (hi : j ≤ 256) :
    BitVec.ofNat 64 i ≤ BitVec.ofNat 64 j ↔ i ≤ j := by
  rw [BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

namespace Ending

theorem test {cs : List Case} (checks : Checks exec reg dst pc cs)
    (h : Ending w env shadow r loc lines last xs pc s m)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [] ∧ Ending w env shadow r loc lines last xs
      (Interactive.Entry.Test.select dst (s.get reg) cs) t u ∧
      Console.cycle .terminal (gas+cs.length*2) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,ft,k,le,path⟩ := Expression.Path.test checks s
  have step := path 0
  rw [Nat.zero_add] at step
  obtain ⟨u,last,run⟩ := reach h.active ft step (gas+cs.length*2-k)
  rw [Nat.sub_add_cancel (by omega)] at run
  exact ⟨gas+cs.length*2-k,t,u,by omega,ft,h.move ft last,run⟩

theorem step (h : Ending w env shadow r loc lines last xs pc s m)
    (fr : Frame s t rs) (action : Block.atInstruction pc s = .ok (.internal,located dst t)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (save : ∀ r ∈ [XReg.X1,.X4,.X9,.X10,.X11,.X12,.X13,.X24],r ∉ rs := by decide) :
    ∃ b, Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,next,_,eq⟩ := h.active.advance fr action gas plain (save _ (by decide)) (save _ (by decide))
    (save _ (by decide)) (save _ (by decide)) (save _ (by decide)) (save _ (by decide))
  exact ⟨b,h.move fr next (by intro r mem; apply save; simp at mem ⊢; grind),eq⟩

end Ending

end GWBasic.Proofs.Text.Terminal
