import GWBasic.Proofs.Text.Terminal.Reader

/-! The delimiter checks used before and after each argument. The fourth field always reports a syntax error, even if it is empty. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame located compared compared_eq compared_ge)
open Kraken.AArch64 (MachineState)
open Spec (Code)
open Statement (Fragment)
open Interactive.Entry.Flow (head)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {pc : Int64} {loc : Option Nat} {lines : List Spec.Line} {gas n a last : Nat} {xs : Code}
  {r : Fragment} {vs : Args} {key : Setting} {idx : Nat}

namespace Reader

theorem limit (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenField_4 s m)
    (bound : idx ≤ 3) (gas : Nat) :
    ∃ t u, Reader w env shadow r loc lines last n xs key vs idx
      (if 3 ≤ idx then textpc%L.syntax else textpc%L.screenField_12) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.focus.machine.step (textstep%L.screenField_4 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.step (textstep%L.screenField_8 _) gas
  have cmp : (compared s .X2 470).ge = true ↔ 3 ≤ idx := by
    rw [compared_ge,decide_eq_true_eq,h.ptr,BitVec.le_def,BitVec.toNat_ofNat,slot]
    change 470 ≤ (464 + 2 * idx) % 2^64 ↔ _
    omega
  simp only [cmp] at hu
  exact ⟨_,u,h.keep Frame.refl.cmp hu (ka.trans ku),ea.trans eu⟩

theorem beginField (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenField_12 s m)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Reader w env shadow r loc lines last n xs key vs idx (beginPC (head xs)) t u ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  rw [←beginPC_eq]
  exact h.inspect "screenEmpty" textpc%L.screenEmpty beforeChecks gas

theorem finishField (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenApply s m)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Reader w env shadow r loc lines last n xs key vs idx (endPC (head xs)) t u ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  rw [←endPC_eq]
  exact h.inspect "screenReady" textpc%L.screenReady followingChecks gas

theorem first {mid yes no : Int64}
    (h : Reader w env shadow r loc lines last n xs key vs idx pc s m)
    (bound : idx ≤ 3)
    (cmp : Block.atInstruction pc s = .ok (.internal,located mid (compared s .X2 464)))
    (jne : ∀ t, Block.atInstruction mid t = .ok (.internal,located (if !t.equal then no else yes) t))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : mid ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Reader w env shadow r loc lines last n xs key vs idx
      (if idx = 0 then yes else no) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.focus.machine.step cmp (gas+1) plain
  obtain ⟨u,hu,ku,eu⟩ := ha.step (jne _) gas second
  have eq : (compared s .X2 464).equal = true ↔ idx = 0 := by
    rw [compared_eq,beq_iff_eq,h.ptr,← BitVec.toNat_inj,BitVec.toNat_ofNat,slot]
    change (464 + 2 * idx) % 2^64 = 464 ↔ _
    omega
  simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,eq,ite_not] at hu
  exact ⟨_,u,h.keep Frame.refl.cmp hu (ka.trans ku),ea.trans eu⟩

theorem separator (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenField_52 s m)
    (gas : Nat) :
    ∃ t u, Reader w env shadow r loc lines last n xs key vs idx
      (if head xs = 44 then textpc%L.screenNext else textpc%L.screenApply) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := h.focus.machine.step (textstep%L.screenField_52 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := ha.step (textstep%L.screenField_56 _) gas
  have eq : (compared s .X1 44).equal = true ↔ head xs = 44 := by
    rw [compared_eq,beq_iff_eq,h.focus.cursor.head]
    change CPU.widen (head xs) = CPU.widen 44 ↔ _
    exact Interactive.Entry.Scan.byte_eq
  simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,eq,ite_not] at hu
  exact ⟨_,u,h.keep Frame.refl.cmp hu (ka.trans ku),ea.trans eu⟩

end Reader
end GWBasic.Proofs.Text.Terminal
