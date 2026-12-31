import GWBasic.Proofs.Text.Expression.Binary.Apply

/-! The recursive parser evaluates the right operand. The machine returns through its pending
frame and continues the precedence loop with the result. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (splitGas)
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Spec (Code Datum)
open Interactive.Entry.Flow (size)
open Spec.Session (perform)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat} {a n need : Nat} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {prec : Nat}

namespace Binary

open Spec.Expression (Infix)
open Interactive.Entry.Store (tag)

variable {op : Infix} {zs : Code} {i : Nat} {word : Word} {left right : Datum}

theorem resume (run : Apply P) (earlier : ∀ i < fuel, More P i)
    (bounds : Bounds st left word a) (scope : Scope st prec) (room : st.room zs)
    (used : Consumed zs ys) (depth : 4 * (args ys).length + 2 ≤ fuel)
    (cont : Parsed P w shadow r loc lines last dst st zs prec pending k) :
    Parsed P w shadow r loc lines last dst (save st left word a op) ys (rank op+1) pending
      (fun e t p => perform .terminal t loc e
        (Spec.Expression.apply op left p.1 >>= fun v => Spec.Expression.more w fuel prec v p.2) k) := by
  intro env xs n s m right gas consumed done top val enough
  rw [budget_save] at enough
  obtain ⟨j,rfl⟩ := splitGas gas 118
  obtain ⟨g,t,u,le,h,lhs,rhs,tag,count,eq⟩ := operands top val bounds done j
  dsimp only
  rw [eq,Action.bind]
  apply run pending _ h lhs rhs tag count (by omega)
  intro env s m v gas after out pay
  obtain ⟨i,rfl⟩ := splitGas fuel 1
  exact earlier i (by omega) pending k scope room (used.trans consumed) after out
    (by have := consumed.shorter;omega) pay trivial cont

theorem pushCase (run : Apply P) : PushCase P := by
  intro fuel sub earlier w shadow env r loc lines last dst st n zs xs ys prec s m v op gas
    pending k scope room first input second symbols h val tag depth enough cont
  let need := 2328135 + st.credit + 32000 + 500000 * (args ys).length + 60
  have lt := second.shorter
  have pay : need + 5 * size xs + 119 ≤ gas := by
    unfold budget at enough
    unfold need;omega
  obtain ⟨g,t,u,le,top,init,eq⟩ := push h val tag room first second input symbols pay
  have next : budget (save st v (s.get .X17) n op) ys + 60 ≤ g := by
    rw [budget_save];unfold budget;unfold need at le;omega
  have lower : 4 * (args ys).length + 2 ≤ fuel := by omega
  rw [eq,following,Action.bind]
  apply sub fuel (Nat.le_refl _) pending _ top init (Binary.scope _ _ _ _ _) lower next
  exact resume run earlier (bounds h val) scope room (first.trans second) lower cont

theorem infixCase (run : Apply P) : InfixCase P := enter (pushCase run)

end Binary
end GWBasic.Proofs.Text.Expression
