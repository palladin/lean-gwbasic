import GWBasic.Proofs.Text.Bridge

/-! A block proved for an exact instruction count can be followed by
an arbitrary continuation, even when the last PC is not a region exit.
A premature stop retains positive gas and cannot satisfy the premise. -/

namespace GWBasic.Proofs.Text.Block

open Core AArch64 ImageIndex
open Kraken.AArch64 (MachineState)

variable {region : Region} {s : CPU.State} {m : MachineState} {g : Nat}
  {dst : CPU.State} {bs : List UInt8}

private theorem positive (eq : stop (g+1) s = output bs (stop 0 dst)) : False := by
  cases bs with
  | cons => cases eq
  | nil =>
    change stop (g+1) s = stop 0 dst at eq
    simp [stop] at eq

private theorem trace (rep : Represents s m) (path : run region g s = output bs (stop 0 dst)) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept region s dst ∧
      ∀ left, physical (left+g) m = output bs (physical left u) := by
  induction g generalizing s m bs with
  | zero =>
    cases bs with
    | cons => cases path
    | nil =>
      change stop 0 s = stop 0 dst at path
      simp [stop] at path
      subst dst
      exact ⟨m,rep,.refl _,.refl _ _,fun _ => rfl⟩
  | succ g ih =>
    rw [run] at path
    split at path
    · exact False.elim (positive path)
    rename_i continues
    have ne : s.pc ≠ pollPC := by intro h; exact continues (by simp [h])
    split at path
    · rename_i u action
      split at path
      · rename_i saved
        obtain ⟨v,actual,next,frame⟩ := single rep ne action
        obtain ⟨t,endrep,kept,low,eq⟩ := ih next path
        refine ⟨t,endrep,frame.trans kept,saved.trans low,fun left => ?_⟩
        rw [←Nat.add_assoc,←eq left,physical,advance,actual]
        rfl
      · exact False.elim (positive path)
    · rename_i b u action
      split at path
      · rename_i saved
        obtain ⟨v,actual,next,frame⟩ := single rep ne action
        cases bs with
        | nil => cases path
        | cons a bs =>
          change Freer.impure (.writeByte b) _ =
            .impure (.writeByte a) (fun _ => output bs (stop 0 dst)) at path
          obtain ⟨_,op,k⟩ := Freer.impure.inj path
          have same : b = a := by cases (eq_of_heq op);rfl
          subst a
          have rest : run region g u = output bs (stop 0 dst) := congrFun (eq_of_heq k) ()
          obtain ⟨t,endrep,kept,low,eq⟩ := ih next rest
          refine ⟨t,endrep,frame.trans kept,saved.trans low,fun left => ?_⟩
          rw [←Nat.add_assoc,physical,advance,actual]
          change Freer.impure (.writeByte b) (fun _ => physical (left+g) v) = _
          rw [eq]
          rfl
      · exact False.elim (positive path)
    · exact False.elim (positive path)

theorem append (rep : Represents s m) (path : run region g s = output bs (stop 0 dst))
    (left : Nat) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper m.data u.data ∧ Kept region s dst ∧
      Console.cycle .terminal (left+g) (.running none m) =
        output bs (Console.cycle .terminal left (.running none u)) := by
  obtain ⟨u,last,kept,low,eq⟩ := trace rep path
  exact ⟨u,last,kept,low,by rw [physical_eq,physical_eq,eq]⟩

end GWBasic.Proofs.Text.Block
