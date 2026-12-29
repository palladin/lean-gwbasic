import GWBasic.Proofs.Interactive.Print.Loop

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (spaces)

verify_pc L.print .. L.printSpace_20

private theorem space : DropOne pc%L.print pc%L.printFirst := by drop_one L.print to L.printFirst

theorem correct (ops : Expression.Operators) : Handle (.keyword .print) := by
  intro s p stop gas m xs h start _ cur lo
  obtain ⟨g,t,left,run,status,next⟩ := argument space h cur lo
  have shape := h.tokens start
  have rest : Reach (spaces xs) := shape.tail.spaces
  have fuel : budget p (spaces xs) ≤ g := by
    have := Expression.enough p
    have := rest.bound
    have := next.bound
    unfold budget
    omega
  change Sim _ (exec _ pc%L.print m)
  rw [perform start (by decide), run]
  exact loop ops _ false status next rest (spaces_twice xs) (Nat.le_refl _) fuel

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
