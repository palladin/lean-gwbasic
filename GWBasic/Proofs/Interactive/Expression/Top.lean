import GWBasic.Proofs.Interactive.Expression.Priority

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Op Value)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {stop : Nat} {xs : Code} {v : Value}
  {st : Stack} {op : Op}

theorem rank_lt (op : Op) : rank op < 5 := by cases op <;> first | decide | (rename_i rel; cases rel <;> decide)

theorem priority_eq (op : Op) : CPU.widen (priority op) = BitVec.ofNat 64 (32+rank op) := by
  cases op <;> rfl

theorem priority_lt (op : Op) : ¬ (37 : Word) ≤ CPU.widen (priority op) := by
  cases op <;> first | decide | (rename_i rel; cases rel <;> decide)

private theorem peekSaved {left : Value}
    (h : Context s p stop (st.save left op) xs m) (val : Holds m v) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+13) pc%L.atomReady m = exec g pc%L.incoming t ∧
      Context s p stop (st.save left op) xs t ∧ Holds t v ∧ t.get .X8 = CPU.widen (priority op) := by
  let before := {st with ops := st.ops ++ payload left ++ [(bytes left.kind).toUInt8, byte op]}
  have saved : st.save left op = before.push (priority op) := by
    simp [Stack.save, before, Stack.push, pending]
  rw [saved] at h ⊢
  exact peekInfix h val (by cases op <;> first | decide | (rename_i rel; cases rel <;> decide)) gas

/-- At the left edge of an expression the saved priority is 37.
Otherwise it is the priority of a strictly looser operator. -/
private theorem beforePush (h : Context s p stop st xs m) (val : Holds m v)
    (level : LevelStack (rank op+1) st) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+14) pc%L.atomReady m = exec g pc%L.incoming t ∧
      Context s p stop st xs t ∧ Holds t v ∧ ¬ t.get .X8 ≤ CPU.widen (priority op) := by
  cases level with
  | outer boundary =>
    obtain ⟨g,t,lo,run,ctx,out,tag⟩ := peekBoundary h val boundary gas
    exact ⟨g,t,lo,run,ctx,out,by rw [tag]; exact priority_lt op⟩
  | @pending old a prev tighter =>
    obtain ⟨g,t,lo,run,ctx,out,tag⟩ := peekSaved h val (gas+1)
    refine ⟨g,t,by omega,run,ctx,out,?_⟩
    have := rank_lt prev
    rw [tag, priority_eq, priority_eq, Store.ofNat_ge (by omega) (by omega)]
    omega

theorem preparePush (h : Context s p stop st xs m) (val : Holds m v)
    (level : LevelStack (rank op+1) st) (found : incoming (head xs) = CPU.widen (priority op))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+39) pc%L.atomReady m = exec g pc%L.priority_8 t ∧
      Context s p stop st xs t ∧ Holds t v ∧ t.get .X5 = CPU.widen (priority op) := by
  obtain ⟨k,t,lo,run,ctx,out,lt⟩ := beforePush h val level (gas+25)
  obtain ⟨i,rfl⟩ := splitGas k 25
  obtain ⟨g,u,le,step,fr,prio⟩ := comparePriority ctx.cur.val (rfl : t.get .X8 = _) i
  have ne : incoming (head xs) ≠ 37 := by rw [found]; cases op <;> first | decide | (rename_i rel; cases rel <;> decide)
  rw [nextPC, ite_eq_right ne, found, ite_eq_right lt] at step
  exact ⟨g,u,by omega,run.trans step,ctx.keep fr,out.frame fr,(prio ne).trans found⟩

theorem prepareReduce {left right : Value} (h : Context s p stop (st.save left op) xs m)
    (val : Holds m right) (ready : TermReady (rank op) xs) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+108) pc%L.atomReady m = exec g pc%L.sumReduce_52 t ∧
      Context s p stop st xs t ∧ Holds t left ∧ Arithmetic.Other t right ∧ t.get .X8 = opWord op := by
  obtain ⟨k,t,lo,run,ctx,out,tag⟩ := peekSaved h val (gas+70+25)
  obtain ⟨i,rfl⟩ := splitGas k 25
  obtain ⟨j,u,le,step,fr,_⟩ := comparePriority ctx.cur.val tag i
  have order : CPU.widen (priority op) ≤ incoming (head xs) := by
    rw [priority_eq]
    exact priorityBound h.cur.ok ready (Nat.le_of_lt (rank_lt op))
  simp only [nextPC,ite_eq_right (priority_lt op),ite_eq_left order,ite_self] at step
  obtain ⟨a,rfl⟩ := splitGas j 70
  obtain ⟨g,z,more,go,facts⟩ := restore (ctx.keep fr) (out.frame fr) a
  exact ⟨g,z,by omega,run.trans (step.trans go),facts⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
