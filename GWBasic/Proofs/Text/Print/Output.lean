import GWBasic.Proofs.Text.Control.Path
import GWBasic.Proofs.Text.Output

/-! A symbolic path that emits bytes and stops at gas zero carries the caller's remaining fuel through the same device events. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs cs : List UInt8} {b : UInt8} {rs : List XReg}


open Block

private theorem early {k : Nat} (h : stop (k+1) s = output bs (stop 0 t)) : False := by
  cases bs with
  | nil => simp [output,stop] at h
  | cons => contradiction

private theorem runOutput {region : Region} (rep : Represents s m)
    (path : run region n s = output bs (stop 0 t)) :
    ∃ u, Represents t u ∧ CPU.PreservesUpper m.data u.data ∧
      ∀ left, physical (left+n) m = output bs (physical left u) := by
  induction n generalizing s m bs with
  | zero =>
    rw [run] at path
    cases bs with
    | cons => contradiction
    | nil =>
      simp [output,stop] at path
      subst t
      exact ⟨m,rep,.refl _,fun _ => rfl⟩
  | succ n ih =>
    rw [run] at path
    split at path
    · exact False.elim (early path)
    rename_i continues
    have ne : s.pc ≠ ImageIndex.pollPC := by intro h; exact continues (by simp [h])
    split at path
    · rename_i u action
      split at path
      · obtain ⟨v,actual,next,frame⟩ := single rep ne action
        obtain ⟨b,last,kept,rest⟩ := ih next path
        refine ⟨b,last,frame.trans kept,fun left => ?_⟩
        rw [←Nat.add_assoc,←rest left,physical,advance,actual]
        rfl
      · exact False.elim (early path)
    · rename_i b u action
      split at path
      · cases bs with
        | nil => contradiction
        | cons a bs =>
          obtain ⟨_,op,k⟩ := Freer.impure.inj path
          have same : b = a := by cases (eq_of_heq op);rfl
          subst a
          have tail : run region n u = output bs (stop 0 t) := congrFun (eq_of_heq k) ()
          obtain ⟨v,actual,next,frame⟩ := single rep ne action
          obtain ⟨c,last,kept,rest⟩ := ih next tail
          refine ⟨c,last,frame.trans kept,fun left => ?_⟩
          rw [←Nat.add_assoc,physical,advance,actual]
          exact congrArg (fun z => output [b] z) (rest left)
      · exact False.elim (early path)
    · exact False.elim (early path)

theorem emitted {region : Region} (rep : Block.Represents (located pc s) m)
    (path : Block.exec region n pc s = output bs (Block.exec region 0 dst t)) (left : Nat) :
    ∃ u, Block.Represents (located dst t) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (left+n) (.running none m) = output bs (Console.cycle .terminal left (.running none u)) := by
  unfold Block.exec at path
  rw [run] at path
  obtain ⟨u,last,kept,same⟩ := runOutput rep path
  exact ⟨u,last,kept,by rw [physical_eq,physical_eq,same]⟩

end GWBasic.Proofs.Text.Print
