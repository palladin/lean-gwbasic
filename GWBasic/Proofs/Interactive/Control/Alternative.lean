import GWBasic.Proofs.Interactive.Control.Nesting
import GWBasic.Proofs.Interactive.Expression.Next

namespace GWBasic.Proofs.Interactive.Entry.Flow.Conditional

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Keyword spaces)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n budget : Nat} {xs : Code}
  {x : Token} {k : Keyword}

theorem afterKeyword (cur : Cursor stop (.keyword k :: xs) m) (pc : Int64)
    (lo : budget + 11500 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.nextChar (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame m t Expression.nextRegs ∧ Cursor stop (spaces xs) t := by
  have bound := cur.toBuffer.tail.bound
  have used : leading (packed xs) ≤ size xs := leading_le _
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+5+leading (packed xs)*5+1 :=
    ⟨gas-(6+leading (packed xs)*5),by omega⟩
  obtain ⟨t,run,fr,next⟩ := Expression.nextCall cur.toBuffer cur.ptr rfl pc j
  exact ⟨j,t,by omega,run,fr,next⟩

private theorem skipped (cur : Cursor stop (x :: xs) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+13) pc%L.skipArm m =
      exec g pc%L.findElse t ∧ Frame m t [.X30,.X4,.X27,.X1] ∧ Cursor stop xs t := by
  obtain ⟨j,t,lo,step,fr,next⟩ := skipToken cur pc%L.skipArm_4 (gas+1)
  obtain ⟨g,rfl⟩ := splitGas j 1
  rw [more (step%L.skipArm _)]
  refine ⟨g,t,by omega,?_,fr,next⟩
  exact step.trans (more (step%L.skipArm_4 _))

/-- Even when skipping unexecuted text the machine may return to an
ordinary statement only at a keyword boundary in code. -/
theorem findElse {mode : ContextMode} (h : Status s p stop m) (cur : Cursor stop xs m)
    (shape : Shape mode xs) (bound : weight xs ≤ capacity) (count : m.get .X6 = .ofNat 64 n)
    (depthBound : n+xs.length ≤ 65535) (lo : 719000 + 23*xs.length ≤ gas) :
    Sim (Spec.takeArm .terminal s p (Spec.alternative n xs)) (exec gas pc%L.findElse m) := by
  induction xs generalizing n m mode gas with
  | nil =>
    obtain ⟨j,rfl⟩ := splitGas gas 2
    execute_pc L.findElse .. L.findElse_4
    have eq : (compared m .X1 0).equal = true := beq_iff_eq.mpr cur.val
    rw [ite_eq_left eq]
    have fr : Frame m (compared m .X1 0) [] := Frame.refl.cmp
    have active := h.keep fr
    exact endLine active.active active.place (cur.keep fr).toBuffer (cur.keep fr).ptr (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at depthBound lo
    obtain ⟨j,rfl⟩ := splitGas gas 10
    obtain ⟨g,t,fuel,step,fr,num⟩ := nesting cur count (by omega) j
    rw [step,alternative_cons]
    have wt : weight xs ≤ capacity := Nat.le_trans (weight_le (List.suffix_cons _ _)) bound
    by_cases hit : found n x
    · obtain ⟨rfl,rfl⟩ := hit
      rw [ite_eq_left (by decide : found 0 (.keyword .otherwise)),
          ite_eq_left (by decide : found 0 (.keyword .otherwise))]
      have inCode : mode = .code := shape.head.1
      subst mode
      have reach : Reach xs := ⟨shape.step,wt⟩
      obtain ⟨k,rfl⟩ := splitGas g 1
      obtain ⟨a,u,left,call,keep,next⟩ := afterKeyword (cur.keep fr) pc%L.selectedArm
        (by omega : 707000+11500 ≤ k)
      rw [more (step%L.elseArm _)]
      have go : exec k pc%L.nextChar (t.put .X30 pc%L.selectedArm) = _ := call
      rw [go]
      exact takeArm ((h.keep fr).keep keep) next reach.spaces (spaces_eq (by
        intro eq; obtain ⟨tail,e⟩ := (head_space next.ok).mp eq; exact space_free _ _ e)) left
    rw [ite_eq_right hit,ite_eq_right hit]
    obtain ⟨k,rfl⟩ := splitGas g 13
    obtain ⟨a,u,left,run,keep,next⟩ := skipped (cur.keep fr) k
    rw [run]
    have := depth_le n x
    exact ih ((h.keep fr).keep keep) next shape.step wt ((keep.reg _ (by decide)).trans num)
      (by omega) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Conditional
