import GWBasic.Proofs.Text.Expression.Steps

/-! A silent computation in a region is a path of exactly the number
of instructions consumed. This lets callers reuse numeric subroutines
with different exit points without changing their proofs. -/

namespace GWBasic.Proofs.Text.Expression.Path

open AArch64 Interactive
open Control.Path (region)
open Block (run stop)
open ImageIndex (pollPC)

variable {rgn : Block.Region} {s t : CPU.State} {gas left n : Nat} {pc dst : Int64}

private theorem length (h : run rgn gas s = stop left t) :
    ∃ k, gas = left+k ∧ ∀ g, run region (g+k) s = run region g t := by
  have done {a : Nat} {u : CPU.State} (eq : stop a u = stop left t) :
      ∃ k, a = left+k ∧ ∀ g, run region (g+k) u = run region g t := by
    simp [stop] at eq
    exact ⟨0,eq.1,fun _ => by rw [eq.2,Nat.add_zero]⟩
  induction gas generalizing s with
  | zero => exact done h
  | succ gas ih =>
    rw [run] at h
    split at h
    · exact done h
    rename_i inside
    have ne : s.pc ≠ pollPC := by intro e; exact inside (by simp [e])
    split at h
    · rename_i u step
      split at h
      · obtain ⟨k,rfl,path⟩ := ih h
        refine ⟨k+1,by omega,fun g => ?_⟩
        have kept : Block.Kept region s u := fun _ no => False.elim no
        rw [←Nat.add_assoc,run,ite_eq_right (by simp [region,ne]),step]
        simpa only [kept,↓reduceIte] using path g
      · exact done h
    · split at h
      · contradiction
      · exact done h
    · exact done h

theorem ofZero (h : Block.exec rgn gas pc s = Block.exec rgn 0 dst t) :
    Path gas pc s dst t := by
  obtain ⟨k,eq,path⟩ := length (left:=0) (t:=Entry.located dst t) h
  exact ⟨k,by omega,path⟩

theorem segment (h : Block.exec rgn gas pc s = Block.exec rgn left dst t)
    (bound : gas ≤ left+n) (endAt : rgn.cut dst = true := by decide +kernel) :
    Path n pc s dst t := by
  rw [Block.exit endAt] at h
  obtain ⟨k,eq,path⟩ := length h
  exact ⟨k,by omega,path⟩

end GWBasic.Proofs.Text.Expression.Path
