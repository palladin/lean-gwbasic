import GWBasic.Proofs.Text.Terminal.Optional

/-! Zero and unsigned upper-bound checks branch to the interpreter's illegal-function-call handler. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame located compared)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code)
open Statement (Fragment)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m : MachineState}
  {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line} {gas i j a last : Nat} {b : UInt8}
  {xs : Code} {r : Fragment} {reg : XReg} {rs : List XReg} {next : Int64} {x : Word}

theorem Ending.maximum (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 256) (value : s.get reg = .ofNat 64 i) (bound : j ≤ 256)
    (cmp : Block.atInstruction pc s = .ok (.internal,located next (compared s reg x)))
    (limit : x = .ofNat 64 j)
    (branch : ∀ t, Block.atInstruction next t =
      .ok (.internal,located (if t.ge && !t.equal then textpc%L.illegal else dst) t)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (plain' : next ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if j < i then textpc%L.illegal else dst)
      (compared s reg x) b ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨a,ha,sa⟩ := h.step (rs:=[]) Frame.refl.cmp cmp (gas+1) plain
  obtain ⟨b,hb,sb⟩ := ha.step (rs:=[]) .refl (branch _) gas plain'
  subst x
  simp only [higher small bound value] at hb
  exact ⟨b,hb,sa.trans sb⟩

theorem Ending.nonzero (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 256) (value : s.get reg = .ofNat 64 i)
    (branch : Block.atInstruction pc s =
      .ok (.internal,located (if s.get reg == 0 then textpc%L.illegal else dst) s)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if i = 0 then textpc%L.illegal else dst) s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,hb,run⟩ := h.step (rs:=[]) .refl branch gas plain
  simp only [zero small value] at hb
  exact ⟨_,hb,run⟩

end GWBasic.Proofs.Text.Terminal
