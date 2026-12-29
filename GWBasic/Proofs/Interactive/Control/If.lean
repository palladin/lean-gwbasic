import GWBasic.Proofs.Interactive.Control.Condition
import GWBasic.Proofs.Interactive.Expression.Atom

namespace GWBasic.Proofs.Interactive.Entry.Flow.Conditional

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Expression

private def continuation (s : Spec.State) (p : Spec.Cursor) (xs : Code) : Finish :=
  fun col v rest =>
    Spec.chooseArm .terminal {s with column := col} {p with body := []} v
      (xs.drop ((splitArgs xs).1.length - rest.length))

private theorem branch (s : Spec.State) (p : Spec.Cursor) (xs : Code) :
    Spec.branch .terminal s {p with body := []} xs =
      present s p (full s.work.vars (splitArgs xs).1) (continuation s p xs) := by
  dsimp only [Spec.branch]
  rw [readExpression, evaluate_eq_present (p := p)]
  rfl

theorem correct (fixLine : Correction) : Handle (.keyword .branch) := by
  intro s p stop gas m xs h start _ cur fuel
  have parse : Spec.parseStatement p.body = .ok (.branch (spaces xs),[]) := by
    rw [Spec.parseStatement,start]; rfl
  rw [Spec.execute,parse]
  change Sim (Spec.branch .terminal s {p with body := []} (spaces xs)) (exec gas pc%L.ifCmd m)
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,left,step,fr,args⟩ := afterKeyword cur pc%L.ifCmd_4
    (by omega : 2246000 + extra p + 11500 ≤ j)
  have enter : exec j pc%L.nextChar (m.put .X30 pc%L.ifCmd_4) = _ := step
  obtain ⟨i,rfl⟩ := splitGas g 1
  rw [branch,more (step%L.ifCmd _),enter,more (step%L.ifCmd_4 _)]
  have src : Reach (spaces xs) := (h.tokens start).tail.spaces
  have base : reserve p + 240 ≤ 1160240 := by unfold reserve; split <;> decide
  have costBound := bound args src
  apply atom operators (h.keep fr) args src (trimmed args.ok) pc%L.ifCmd_8 base (by omega)
  intro col k ys v u used status next shape free val _ enough
  unfold continuation
  rw [used.drop]
  have atEnd : Status {s with column := col} {p with body := []} stop u :=
    ⟨status.active,status.place,⟨trivial, Nat.zero_le _⟩⟩
  exact chooseArm fixLine atEnd next shape free val (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Conditional
