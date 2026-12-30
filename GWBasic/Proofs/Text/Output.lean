import GWBasic.Proofs.Text.Accept

namespace GWBasic.Proofs.Text.Block

open Core AArch64 Interactive.Entry
open Kraken.AArch64 (MachineState)

variable {region : Region} {s : CPU.State} {m : MachineState} {left : Nat} {dst : CPU.State}

private theorem unwrite {x y} {b : UInt8} {rest : Trace}
    (h : Realizes region s m.data x y)
    (eq : x = .impure (.writeByte b) fun _ => rest) :
    ∃ tail, Realizes region s m.data rest tail ∧ y = .impure (.writeByte b) fun _ => tail := by
  cases h with
  | atBoundary => contradiction
  | @write c v u tail =>
    have same := Freer.impure.inj eq
    obtain ⟨_, op, k⟩ := same
    have byte : c = b := by cases (eq_of_heq op); rfl
    subst c
    have bodies : v = rest := congrFun (eq_of_heq k) ()
    subst v
    exact ⟨_, tail, rfl⟩

private theorem realized_output {y : Cycle State} {bs : List UInt8}
    (h : Realizes region s m.data (output bs (stop left dst)) y) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept region s dst ∧
      y = output bs (Console.cycle .terminal left (.running none u)) := by
  induction bs generalizing y with
  | nil =>
    change Realizes region s m.data (stop left dst) y at h
    cases h with
    | atBoundary rep kept low =>
      refine ⟨_, rep, kept, low, ?_⟩
      rw [physical_eq]
      rfl
  | cons b bs ih =>
    change Realizes region s m.data (.impure (.writeByte b) fun _ => output bs (stop left dst)) y at h
    obtain ⟨tail, real, out⟩ := unwrite (m := m) (b := b) (rest := output bs (stop left dst)) h rfl
    obtain ⟨u, rep, kept, low, eq⟩ := ih real
    exact ⟨u, rep, kept, low, by rw [out, eq]; rfl⟩

/-- All bytes issued before the boundary are genuine terminal requests
in order. The continuation starts with precisely the remaining budget. -/
theorem emits {g bs} (rep : Represents s m)
    (path : run region g s = output bs (stop left dst)) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept region s dst ∧
      Console.cycle .terminal g (.running none m) =
        output bs (Console.cycle .terminal left (.running none u)) := by
  have real := sound region g rep (.refl _) (.refl _ _)
  rw [path] at real
  rw [physical_eq]
  exact realized_output real

verify_text L.device_put .. L.device_put

theorem put (s : CPU.State) (gas : Nat) (inside : region.cut textpc%L.device_put = false) :
    exec region (gas + 1) textpc%L.device_put s =
      .impure (.writeByte (CPU.byte (s.get .X0))) fun _ =>
        exec region gas (CPU.returnPC s .X30) s := by
  have act := textstep%L.device_put s
  have check : (region.cut textpc%L.device_put || textpc%L.device_put == ImageIndex.pollPC) = false := by
    rw [inside]; decide +kernel
  unfold atInstruction at act
  unfold exec
  rw [run]
  unfold located at *
  rw [check, ite_eq_right (by decide : ¬ false = true), act]
  exact ite_eq_left (show Kept region _ _ from fun _ _ => rfl)

end GWBasic.Proofs.Text.Block
