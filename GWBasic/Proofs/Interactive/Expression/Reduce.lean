import GWBasic.Proofs.Interactive.Expression.Arithmetic
import GWBasic.Proofs.Interactive.Expression.Push
import GWBasic.Proofs.Interactive.Expression.Top

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

theorem reduceOperator : Reduce := by
  intro s p stop st xs m gas budget left right op h val ready base enough rest finish next
  obtain ⟨j,rfl⟩ := splitGas gas 108
  obtain ⟨k,t,le,step,ctx,l,r,tag⟩ := prepareReduce h val ready j
  rw [step]
  have out := numericReduce l r tag (by omega : budget + cost xs + 300 + 1784 ≤ k)
  generalize Spec.applyOp op left right = result at out ⊢
  cases out with
  | ok fuel ft ans go =>
    rw [go]
    exact next (col := s.column) (ctx.keep ft) ans fuel
  | overflow fuel ft go =>
    rw [go]
    exact diagnostic .overflow (ctx.status.keep ft) (by omega)
  | warning fuel ft col ans go | zero fuel ft col ans go =>
    rw [go]
    apply Match.output
    exact next (col := 0) (ctx.zero ft col) ans fuel

theorem operators : Operators := ⟨pushOperator, reduceOperator, finishGroup⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
