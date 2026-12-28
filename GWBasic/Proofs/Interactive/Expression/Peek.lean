import GWBasic.Proofs.Interactive.Expression.Select

/-! Inspect the operator stack without removing a byte. Resolve unary minus before testing an infix operator. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces BinaryOp)
open Spec.Parser (operand factor expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : BinaryOp}

variable {b : UInt8}

verify_pc L.atomReady .. L.sumTest_16

private theorem peekTop (top : m.get .X6 = .ofNat 64 (n+1)) (fit : n < 65536) (lo : 64000 ≤ n)
    (byte : m.read (.ofNat 64 n) = b) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.atomReady m = exec gas (if b = 45 then pc%L.popOperator else pc%L.atomReady_32) t ∧
      Frame m t [.X0,.X27,.X8] ∧ t.get .X8 = CPU.widen b := by
  execute_pc L.atomReady .. L.atomReady_8
  have ne : m.get .X6 ≠ 64000#64 := by
    rw [top, ne_eq, ← BitVec.toNat_inj]; simp; omega
  rw [ite_eq_right (by simp [compared_eq, get_put, ne])]
  execute_pc L.atomReady_12 .. L.atomReady_28
  have dec : m.get .X6 - 1 = .ofNat 64 n := by
    rw [top, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have test : (CPU.widen b == 45) = true ↔ b = 45 := beq_iff_eq.trans (Scan.byte_eq (v := 45))
  simp only [compared_eq, get_compared, get_put, read_put, read_compared, ite_true, reduceCtorEq,
    ite_false, dec, small_mask fit, byte, test]
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_compared, get_put]

private theorem peek (h : Context s p stop (st.push b) xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.atomReady m = exec gas
        (if b = 45 then pc%L.popOperator else pc%L.atomReady_32) t ∧
      Context s p stop (st.push b) xs t ∧ Holds t v ∧ t.get .X8 = CPU.widen b := by
  have room := h.room
  simp only [Stack.push, List.length_append, List.length_singleton, capacity] at room
  have ptr : m.get .X6 = .ofNat 64 (64000+st.ops.length+1) := by
    rw [h.saved.top]; simp [Stack.push,Nat.add_assoc]
  obtain ⟨_,last⟩ := bytesAt.append.mp h.saved.bytes
  obtain ⟨t,run,fr,op⟩ := peekTop ptr (by omega) (by omega) (bytesAt.cons.mp last).1 gas
  exact ⟨t,run,h.keep fr,val.frame fr,op⟩

theorem peekMinus (h : Context s p stop (st.push 45) xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.atomReady m = exec gas pc%L.popOperator t ∧
      Context s p stop (st.push 45) xs t ∧ Holds t v := by
  obtain ⟨t,run,ctx,out,_⟩ := peek h val gas
  exact ⟨t,run,ctx,out⟩

private theorem checkTag (h : Context s p stop (st.push b) xs m) (val : Holds m v)
    (ne : b ≠ 45) (gas : Nat) :
    ∃ t, exec (gas+10) pc%L.atomReady m =
        exec gas (if b = 0 then pc%L.pendingOp else pc%L.productTest) t ∧
      Context s p stop (st.push b) xs t ∧ Holds t v := by
  obtain ⟨t,run,ctx,out,op⟩ := peek h val (gas+2)
  rw [run,ite_eq_right ne]
  execute_pc L.atomReady_32 .. L.atomReady_36
  have eq : (CPU.widen b == 0) = true ↔ b = 0 := beq_iff_eq.trans (Scan.byte_eq (v := 0))
  simp only [compared_eq,op,eq]
  have fr : Frame t (compared t .X8 0) [] := Frame.refl.cmp
  exact ⟨_,rfl,ctx.keep fr,out.frame fr⟩

theorem peekSum (h : Context s p stop (st.push 0) xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+10) pc%L.atomReady m = exec gas pc%L.pendingOp t ∧
      Context s p stop (st.push 0) xs t ∧ Holds t v :=
  checkTag h val (by decide) gas

inductive OuterStack : Stack → Prop
  | outer (dst back) : OuterStack ⟨[],dst,back⟩
  | inner (st : Stack) (kind : Option NumericType) : OuterStack (st.push (opcode kind))

theorem peekBoundary (h : Context s p stop st xs m) (val : Holds m v)
    (atEnd : OuterStack st) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+10) pc%L.atomReady m = exec g pc%L.productTest t ∧
      Context s p stop st xs t ∧ Holds t v := by
  cases atEnd with
  | outer dst back =>
    execute_pc L.atomReady .. L.atomReady_8
    rw [ite_eq_left (by simp [compared_eq,get_put,h.saved.top])]
    simp only [get_put,ite_true,BitVec.shiftLeft_zero]
    have fr : Frame m (compared (m.put .X0 64000) .X6 64000) [.X0] := (Frame.refl.put (by decide)).cmp
    exact ⟨_,_,by omega,rfl,h.keep fr,val.frame fr⟩
  | inner base kind =>
    have ne : opcode kind ≠ 45 ∧ opcode kind ≠ 0 := by
      cases kind with
      | none => decide
      | some k => cases k <;> decide
    obtain ⟨t,run,ctx,out⟩ := checkTag h val ne.1 gas
    rw [ite_eq_right ne.2] at run
    exact ⟨_,t,Nat.le_refl _,run,ctx,out⟩

theorem testProduct (h : Context s p stop st xs m) (val : Holds m v)
    (boundary : OuterStack st) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12) pc%L.atomReady m =
        exec g (if head xs = 42 then pc%L.sumPush else pc%L.sumTest) t ∧
      Context s p stop st xs t ∧ Holds t v := by
  obtain ⟨g,u,fuel,run,ctx,out⟩ := peekBoundary h val boundary (gas+2)
  obtain ⟨i,rfl⟩ := splitGas g 2
  rw [run]
  execute_pc L.productTest .. L.productTest_4
  have test : (u.get .X1 == 42) = true ↔ head xs = 42 := by
    rw [ctx.cur.val, beq_iff_eq]; exact Scan.byte_eq (v := 42)
  simp only [compared_eq, test]
  have fr : Frame u (compared u .X1 42) [] := Frame.refl.cmp
  exact ⟨i,_,by omega,rfl,ctx.keep fr,out.frame fr⟩

private def tests : List Test.Case := [⟨.eq,43,pc%L.sumPush⟩,⟨.eq,45,pc%L.sumPush⟩]

private theorem branches : Test.Chain .X1 pc%L.sumTest_16 pc%L.sumTest tests := by
  test_chain L.sumTest to L.sumTest_16

private theorem target : ∀ b : UInt8, Test.select pc%L.sumTest_16 (CPU.widen b) tests =
    if b = 43 ∨ b = 45 then pc%L.sumPush else pc%L.sumTest_16 := by decide +kernel

theorem testSum (h : Context s p stop st xs m) (val : Holds m v) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.sumTest m =
        exec g (if head xs = 43 ∨ head xs = 45 then pc%L.sumPush else pc%L.popOperator) t ∧
      Context s p stop st xs t ∧ Holds t v := by
  obtain ⟨g,t,fuel,run,fr,_⟩ := h.cur.tests branches (gas+1)
  rw [target] at run
  have step : exec (gas+5) pc%L.sumTest m = _ := run
  rw [step]
  split
  · exact ⟨g,t,by omega,rfl,h.keep fr,val.frame fr⟩
  · obtain ⟨j,rfl⟩ := splitGas g 1
    rw [more (step%L.sumTest_16 _)]
    exact ⟨j,t,by omega,rfl,h.keep fr,val.frame fr⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
