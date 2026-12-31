import GWBasic.Proofs.Text.Evaluation.Focus

/-! A comparison of the current byte followed by either sense of conditional branch. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression
open Core AArch64 Interactive
open Interactive.Entry (Frame located compared compared_eq)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (head)
open Statement (Fragment)
open Spec (Code)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {last : Nat} {a n : Nat} {b : UInt8}

theorem Focus.test (h : Focus w env shadow r loc lines last n xs pc s m)
    (b : UInt8) (yes no : Int64)
    (cmp : Block.atInstruction pc s = .ok (.internal,located (pc+4) (compared s .X1 (CPU.widen b))))
    (branch : ∀ a, Block.atInstruction (pc+4) a =
      .ok (.internal,located (if a.equal then yes else no) a))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t [] ∧ Focus w env shadow r loc lines last n xs (if head xs = b then yes else no) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X1 (CPU.widen b)
  obtain ⟨a,ha,ka,x⟩ := h.machine.step cmp (gas+1) plain
  obtain ⟨u,hu,ku,y⟩ := ha.step (branch t) gas second
  have eq : t.equal = true ↔ head xs = b := by
    simp only [t,compared_eq,h.cursor.head,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq
  simp only [eq] at hu
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,fr,h.move fr hu (ka.trans ku),x.trans y⟩

theorem Focus.require (h : Focus w env shadow r loc lines last n xs pc s m)
    (b : UInt8) (yes : Int64)
    (cmp : Block.atInstruction pc s = .ok (.internal,located (pc+4) (compared s .X1 (CPU.widen b))))
    (jne : ∀ a, Block.atInstruction (pc+4) a =
      .ok (.internal,located (if !a.equal then textpc%L.syntax else yes) a))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t [] ∧ Focus w env shadow r loc lines last n xs (if head xs = b then yes else textpc%L.syntax) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) :=
  h.test b yes textpc%L.syntax cmp (by intro a;rw [jne];cases a.equal <;> rfl) gas plain second

end GWBasic.Proofs.Text.Evaluation
