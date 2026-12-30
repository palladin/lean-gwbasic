import GWBasic.Proofs.Text.Shared

/-! A silent segment preserves all the unused gas. Its conclusion
holds for any budget supplied by the caller. -/

namespace GWBasic.Proofs.Text.Block

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineState)

variable {region : Region} {s t : CPU.State} {m : MachineState} {cost : Nat} {pc dst : Int64}

private theorem stopped {g : Nat} (h : stop (g+1) s = stop 0 t) : False := by
  simp [stop] at h

private theorem quiet (rep : Represents s m) (path : run region cost s = stop 0 t) :
    ∃ b, Represents t b ∧ CPU.PreservesUpper m.data b.data ∧
      ∀ left, physical (left+cost) m = physical left b := by
  induction cost generalizing s m with
  | zero =>
    rw [run] at path
    simp [stop] at path
    subst t
    exact ⟨m,rep,.refl _,fun _ => rfl⟩
  | succ cost ih =>
    rw [run] at path
    split at path
    · exact False.elim (stopped path)
    rename_i continues
    have ne : s.pc ≠ pollPC := by intro h; exact continues (by simp [h])
    split at path
    · rename_i u action
      split at path
      · obtain ⟨v,actual,next,frame⟩ := single rep ne action
        obtain ⟨b,last,kept,rest⟩ := ih next path
        refine ⟨b,last,frame.trans kept,fun left => ?_⟩
        rw [←Nat.add_assoc,←rest left,physical,advance,actual]
        rfl
      · exact False.elim (stopped path)
    · split at path
      · cases path
      · exact False.elim (stopped path)
    · exact False.elim (stopped path)

theorem silent (rep : Represents (located pc s) m)
    (path : exec region cost pc s = exec region 0 dst t) (left : Nat) :
    ∃ b, Represents (located dst t) b ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (left+cost) (.running none m) = Console.cycle .terminal left (.running none b) := by
  unfold exec at path
  rw [run] at path
  obtain ⟨b,last,kept,same⟩ := quiet rep path
  exact ⟨b,last,kept,by rw [physical_eq,physical_eq,same]⟩

end GWBasic.Proofs.Text.Block
