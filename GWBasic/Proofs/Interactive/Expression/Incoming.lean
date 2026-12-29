import GWBasic.Proofs.Interactive.LiteralText
import GWBasic.Proofs.Interactive.Tests

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64

variable {m : CPU.State} {b : UInt8}

verify_pc L.incoming .. L.priority_4

/-- 37 is the sentinel for a delimiter or the end of the token stream. -/
def incoming (b : UInt8) : Word :=
  if b = 42 then 32 else if b = 47 then 32 else if b = 92 then 33 else
  if b = 243 then 34 else if b = 43 then 35 else if b = 45 then 35 else
  if b = 60 ∨ b = 61 ∨ b = 62 then 36 else 37

theorem relRange : ∀ b : UInt8, (!(decide (3 ≤ CPU.widen b - 60))) = true ↔
    b = 60 ∨ b = 61 ∨ b = 62 := by decide +kernel

/-- The first comparison of the incoming and saved priorities is made
at priority for an operator, or at incoming+80 for a delimiter. -/
def priorityPC (b : UInt8) : Int64 := if incoming b = 37 then pc%L.incoming_80 else pc%L.priority

private def Routes (pc : Int64) (fuel : Nat) (b : UInt8) : Prop :=
  ∀ (m : CPU.State), m.get .X1 = CPU.widen b → ∀ gas : Nat,
  ∃ g t, gas ≤ g ∧ exec (gas+fuel) pc m = exec g (priorityPC b) t ∧
    Frame m t [.X0,.X5] ∧ (incoming b ≠ 37 → t.get .X5 = incoming b)

private theorem tests {pc test next : Int64} {cases : List Test.Case} {fuel : Nat} {n : Word}
    (init : ∀ g s, exec (g+1) pc s = exec g test (s.put .X5 n))
    (chain : Test.Chain .X1 next test cases)
    (route : Test.select next (CPU.widen b) cases = if incoming b = n then pc%L.priority else next)
    (value : n ≠ 37) (rest : incoming b ≠ n → Routes next fuel b) :
    Routes pc (fuel + cases.length*2 + 1) b := by
  intro m cur gas
  let a := m.put .X5 n
  have move : Frame m a [.X0, .X5] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,fr,run⟩ := chain.run a (gas+fuel)
  have both := move.trans (fr.weaken (by decide))
  rw [move.reg _ (by decide),cur,route] at run
  rw [← Nat.add_assoc,← Nat.add_assoc,init,run]
  by_cases hit : incoming b = n
  · rw [ite_eq_left hit,priorityPC,hit,ite_eq_right value]
    exact ⟨g,t,by omega,rfl,both,fun _ => by rw [fr.reg _ (by decide)]; simp [a,get_put]⟩
  rw [ite_eq_right hit]
  obtain ⟨k,rfl⟩ := splitGas g fuel
  obtain ⟨j,u,lo,step,keep,tag⟩ := rest hit t ((both.reg _ (by decide)).trans cur) k
  exact ⟨j,u,by omega,step,both.trans keep,tag⟩

private theorem delimiter (lo : incoming b ≠ 32) (lo' : incoming b ≠ 33)
    (mid : incoming b ≠ 34) (hi : incoming b ≠ 35) : Routes pc%L.incoming_64 6 b := by
  intro m cur gas
  have last : ∀ v : UInt8, incoming v ≠ 32 → incoming v ≠ 33 → incoming v ≠ 34 →
      incoming v ≠ 35 → incoming v = if v = 60 ∨ v = 61 ∨ v = 62 then 36 else 37 := by decide +kernel
  execute_pc L.incoming_64 .. L.incoming_76
  simp only [priorityPC, last b lo lo' mid hi,compared_ge,get_put,
    ite_true,reduceCtorEq,ite_false,cur,relRange]
  by_cases rel : b = 60 ∨ b = 61 ∨ b = 62
  · simp only [rel,ite_true,ite_eq_right (by decide : (36 : Word) ≠ 37)]
    refine ⟨gas+2,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_compared,get_put]
  · simp only [rel,ite_false,ite_true]
    refine ⟨gas+2,_,by omega,rfl,?_,by simp⟩
    keep_registers

private def group0 : List Test.Case := [⟨.eq,42,pc%L.priority⟩,⟨.eq,47,pc%L.priority⟩]

private theorem table0 : ∀ v : UInt8,
    Test.select pc%L.incoming_20 (CPU.widen v) group0 =
    if incoming v = 32 then pc%L.priority else pc%L.incoming_20 := by decide +kernel

private theorem chain0 : Test.Chain .X1 pc%L.incoming_20 pc%L.incoming_4 group0 := by
  test_chain L.incoming_4 to L.incoming_20

private def group1 : List Test.Case := [⟨.eq,92,pc%L.priority⟩]

private theorem table1 : ∀ v : UInt8,
    Test.select pc%L.incoming_32 (CPU.widen v) group1 =
    if incoming v = 33 then pc%L.priority else pc%L.incoming_32 := by decide +kernel

private theorem chain1 : Test.Chain .X1 pc%L.incoming_32 pc%L.incoming_24 group1 := by
  test_chain L.incoming_24 to L.incoming_32

private def group2 : List Test.Case := [⟨.eq,243,pc%L.priority⟩]

private theorem table2 : ∀ v : UInt8,
    Test.select pc%L.incoming_44 (CPU.widen v) group2 =
    if incoming v = 34 then pc%L.priority else pc%L.incoming_44 := by decide +kernel

private theorem chain2 : Test.Chain .X1 pc%L.incoming_44 pc%L.incoming_36 group2 := by
  test_chain L.incoming_36 to L.incoming_44

private def group3 : List Test.Case := [⟨.eq,43,pc%L.priority⟩,⟨.eq,45,pc%L.priority⟩]

private theorem table3 : ∀ v : UInt8,
    Test.select pc%L.incoming_64 (CPU.widen v) group3 =
    if incoming v = 35 then pc%L.priority else pc%L.incoming_64 := by decide +kernel

private theorem chain3 : Test.Chain .X1 pc%L.incoming_64 pc%L.incoming_48 group3 := by
  test_chain L.incoming_48 to L.incoming_64

theorem classify (cur : m.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+22) pc%L.incoming m = exec g (priorityPC b) t ∧
      Frame m t [.X0,.X5] ∧ (incoming b ≠ 37 → t.get .X5 = incoming b) := by
  suffices Routes pc%L.incoming 22 b from this m cur gas
  refine tests (fuel := 17) (fun g s => more (step%L.incoming s))
    chain0 (table0 b) (by decide) fun ne0 => ?_
  refine tests (fuel := 14) (fun g s => more (step%L.incoming_20 s))
    chain1 (table1 b) (by decide) fun ne1 => ?_
  refine tests (fuel := 11) (fun g s => more (step%L.incoming_32 s))
    chain2 (table2 b) (by decide) fun ne2 => ?_
  refine tests (fuel := 6) (fun g s => more (step%L.incoming_44 s))
    chain3 (table3 b) (by decide) fun ne3 => ?_
  exact delimiter ne0 ne1 ne2 ne3

/-- Reduce when the incoming operator binds no more tightly. If neither
side has an operator the rest of the atom code handles the delimiter. -/
def nextPC (b : UInt8) (top : Word) : Int64 :=
  if incoming b = 37 then
    if 37 ≤ top then pc%L.popOperator else pc%L.sumReduce
  else if top ≤ incoming b then pc%L.sumReduce else pc%L.priority_8

set_option maxHeartbeats 600000 in
theorem comparePriority {top : Word} (cur : m.get .X1 = CPU.widen b)
    (saved : m.get .X8 = top) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+25) pc%L.incoming m = exec g (nextPC b top) t ∧
      Frame m t [.X0,.X5] ∧ (incoming b ≠ 37 → t.get .X5 = incoming b) := by
  obtain ⟨g,t,left,run,fr,prio⟩ := classify cur (gas+3)
  obtain ⟨k,rfl⟩ := splitGas g 3
  have tag := (fr.reg .X8 (by decide)).trans saved
  rw [run, priorityPC, nextPC]
  by_cases delimiter : incoming b = 37
  · rw [ite_eq_left delimiter,ite_eq_left delimiter]
    execute_pc L.incoming_80 .. L.incoming_84
    by_cases last : 37 ≤ top
    · rw [ite_eq_right (by simp only [compared_ge,tag,Bool.not_eq_true',decide_eq_false_iff_not]; exact not_not_intro last), ite_eq_left last,
        more (step%L.incoming_88 _)]
      exact ⟨k,_,by omega,rfl,fr.cmp,prio⟩
    rw [ite_eq_left (by simp only [compared_ge,tag,Bool.not_eq_true',decide_eq_false_iff_not]; exact last), ite_eq_right last]
    exact ⟨k+1,_,by omega,rfl,fr.cmp,prio⟩
  rw [ite_eq_right delimiter,ite_eq_right delimiter]
  execute_pc L.priority .. L.priority_4
  simp only [compared_ge, BitVec.shiftLeft_zero, tag, prio delimiter, decide_eq_true_eq]
  exact ⟨k+1,_,by omega,rfl,fr.cmp,prio⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
