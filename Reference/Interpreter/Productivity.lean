import Reference.Interpreter.Interpret
import GWBasic.Proofs.Core.Program
import GWBasic.Proofs.Core.Observation

namespace GWBasic.Reference

/-- Every executed statement emits a step before the next recursive call.
Thus a budget of n statements suffices to observe n events, even for an infinite loop. -/
theorem interpret_complete (state : BasicState) (fuel : Nat) :
    ∀ n, n ≤ fuel → Complete (takeEvents n ((interpret state).run fuel)) := by
  unfold interpret
  apply Program.run_fix_induction (P := fun f _ t => ∀ n, n ≤ f → Complete (takeEvents n t))
  · intro _ n h
    cases Nat.eq_zero_of_le_zero h
    exact True.intro
  · intro f self ih s n h
    cases n with
    | zero => exact True.intro
    | succ n =>
      have hn := Nat.le_of_succ_le_succ h
      unfold interpret.body execute fallThrough
      cases s.program.statements[s.index]? with
      | none => exact True.intro
      | some pair =>
        obtain ⟨_, stmt⟩ := pair
        intro _
        cases stmt with
        | endProgram | invalid _ => cases n <;> exact True.intro
        | skip =>
          cases s.program.statements[s.index + 1]? with
          | none => cases n <;> exact True.intro
          | some _ => exact ih { s with index := s.index + 1 } n hn
        | goto target =>
          dsimp only
          cases s.program.findLine? target with
          | none => cases n <;> exact True.intro
          | some index => exact ih { s with index } n hn
        | assign dest expr =>
          cases s.program.statements[s.index + 1]? with
          | none => cases n <;> exact True.intro
          | some _ =>
            exact ih { s with index := s.index + 1, env := s.env.set dest (expr.eval s.env) } n hn
        | print expr =>
          cases n with
          | zero => exact True.intro
          | succ n =>
            intro _
            cases s.program.statements[s.index + 1]? with
            | none => cases n <;> exact True.intro
            | some _ => exact ih { s with index := s.index + 1 } n (Nat.le_of_succ_le hn)

theorem interpret_productive (state : BasicState) : Productive (interpret state).run :=
  fun n => ⟨n, fun fuel h => interpret_complete state fuel n h⟩

theorem interpretListing_productive (listing : Listing) : Productive (interpretListing listing).run := by
  unfold interpretListing
  cases BasicState.initial? listing with
  | some state => exact interpret_productive state
  | none =>
    intro n
    refine ⟨0, ?_⟩
    intro fuel _
    cases n <;> exact True.intro

end GWBasic.Reference
