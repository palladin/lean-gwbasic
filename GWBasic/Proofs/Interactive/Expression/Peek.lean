import GWBasic.Proofs.Interactive.Expression.Select

/-! Inspect the operator stack without removing a byte. Resolve unary minus before testing an infix operator. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces BinaryOp)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : BinaryOp}

variable {b : UInt8}

verify_pc L.atomReady .. L.noPending

private theorem peekTop (top : m.get .X6 = .ofNat 64 (n+1)) (fit : n < 65536) (lo : 64000 ≤ n)
    (byte : m.read (.ofNat 64 n) = b) (gas : Nat) :
    ∃ t, exec (gas+9) pc%L.atomReady m = exec gas (if b = 45 then pc%L.popOperator else pc%L.atomReady_36) t ∧
      Frame m t [.X0,.X27,.X8] ∧ t.get .X8 = CPU.widen b := by
  execute_pc L.atomReady .. L.atomReady_8
  have ne : m.get .X6 ≠ 64000#64 := by
    rw [top, ne_eq, ← BitVec.toNat_inj]; simp; omega
  have ge : 64000#64 ≤ m.get .X6 := by
    rw [top, BitVec.le_def, BitVec.toNat_ofNat]; simp; omega
  rw [ite_eq_right (by simp [compared_ge, get_put, ge])]
  execute_pc L.atomReady_12 .. L.atomReady_12
  rw [ite_eq_right (by simp [compared_eq, get_put, ne])]
  execute_pc L.atomReady_16 .. L.atomReady_32
  have dec : m.get .X6 - 1 = .ofNat 64 n := by
    rw [top, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have test : (CPU.widen b == 45) = true ↔ b = 45 := beq_iff_eq.trans (Scan.byte_eq (v := 45))
  simp only [compared_eq, get_compared, get_put, read_put, read_compared, ite_true, reduceCtorEq,
    ite_false, dec, small_mask fit, byte, test]
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_compared, get_put]

private theorem peek (h : Context s p stop (st.push b) xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+9) pc%L.atomReady m = exec gas
        (if b = 45 then pc%L.popOperator else pc%L.atomReady_36) t ∧
      Context s p stop (st.push b) xs t ∧ Holds t v ∧ t.get .X8 = CPU.widen b := by
  have room := h.room
  simp only [Stack.push, List.length_append, List.length_singleton, capacity] at room
  have ptr : m.get .X6 = .ofNat 64 (64000+st.ops.length+1) := by
    rw [h.saved.top]; simp [Stack.push,Nat.add_assoc]
  obtain ⟨_,last⟩ := bytesAt.append.mp h.saved.bytes
  obtain ⟨t,run,fr,op⟩ := peekTop ptr (by omega) (by omega) (bytesAt.cons.mp last).1 gas
  exact ⟨t,run,h.keep fr,val.frame fr,op⟩

theorem peekMinus (h : Context s p stop (st.push 45) xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+9) pc%L.atomReady m = exec gas pc%L.popOperator t ∧
      Context s p stop (st.push 45) xs t ∧ Holds t v := by
  obtain ⟨t,run,ctx,out,_⟩ := peek h val gas
  exact ⟨t,run,ctx,out⟩

inductive OuterStack : Stack → Prop
  | outer (dst back initial) : OuterStack ⟨[],dst,back,initial⟩
  | inner (st : Stack) (kind : Option NumericType) : OuterStack (st.push (opcode kind))

private theorem noPending (h : Context s p stop st xs m) (val : Holds m v)
    (gas : Nat) :
    ∃ t, exec (gas+1) pc%L.noPending m = exec gas pc%L.incoming t ∧
      Context s p stop st xs t ∧ Holds t v ∧ t.get .X8 = 37 := by
  rw [more (step%L.noPending _)]
  have fr : Frame m (m.put .X8 37) [.X8] := Frame.refl.put (by decide)
  exact ⟨_, rfl, h.keep fr, val.frame fr, by simp [get_put]⟩

private theorem checkTag (h : Context s p stop (st.push b) xs m) (val : Holds m v)
    (ne : b ≠ 45) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+13) pc%L.atomReady m =
        exec g (if 32 ≤ b.toNat ∧ b.toNat < 37 then pc%L.incoming else pc%L.noPending) t ∧
      Context s p stop (st.push b) xs t ∧ Holds t v ∧ t.get .X8 = CPU.widen b := by
  obtain ⟨t,run,ctx,out,op⟩ := peek h val (gas+4)
  rw [run,ite_eq_right ne]
  have atLeast (v : UInt8) : CPU.widen v ≤ CPU.widen b ↔ v.toNat ≤ b.toNat := by
    simp [CPU.widen, BitVec.le_def]
  have lo : 32 ≤ t.get .X8 ↔ 32 ≤ b.toNat := by rw [op]; exact atLeast 32
  have hi : 37 ≤ t.get .X8 ↔ 37 ≤ b.toNat := by rw [op]; exact atLeast 37
  execute_pc L.atomReady_36 .. L.atomReady_40
  by_cases lt : b.toNat < 32
  · rw [ite_eq_left (by simp only [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, lo, Nat.not_le.mpr lt, not_false_eq_true]), ite_eq_right (by omega)]
    have fr : Frame t (compared t .X8 32) [] := Frame.refl.cmp
    exact ⟨gas+2,_,by omega,rfl,ctx.keep fr,out.frame fr,op⟩
  rw [ite_eq_right (by simp only [compared_ge, Bool.not_eq_true', decide_eq_false_iff_not, lo]; exact not_not_intro (Nat.le_of_not_gt lt))]
  execute_pc L.atomReady_44 .. L.atomReady_48
  have fr : Frame t (compared (compared t .X8 32) .X8 37) [] := Frame.refl.cmp.cmp
  simp only [compared_ge, get_compared, hi, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_le, Nat.le_of_not_gt lt, true_and]
  exact ⟨gas,_,Nat.le_refl _,rfl,ctx.keep fr,out.frame fr,op⟩

theorem peekInfix (h : Context s p stop (st.push b) xs m) (val : Holds m v)
    (pr : 32 ≤ b.toNat ∧ b.toNat < 37) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+13) pc%L.atomReady m = exec g pc%L.incoming t ∧
      Context s p stop (st.push b) xs t ∧ Holds t v ∧ t.get .X8 = CPU.widen b := by
  have ne : b ≠ 45 := by intro e; subst b; exact (by decide : ¬ (45 : UInt8).toNat < 37) pr.2
  simpa only [ite_eq_left pr] using checkTag h val ne gas

theorem peekBoundary (h : Context s p stop st xs m) (val : Holds m v)
    (atEnd : OuterStack st) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+14) pc%L.atomReady m = exec g pc%L.incoming t ∧
      Context s p stop st xs t ∧ Holds t v ∧ t.get .X8 = 37 := by
  cases atEnd with
  | outer dst back initial =>
    execute_pc L.atomReady .. L.atomReady_8
    rw [ite_eq_right (by simp [compared_ge,get_put,h.saved.top])]
    execute_pc L.atomReady_12 .. L.atomReady_12
    rw [ite_eq_left (by simp [compared_eq,get_put,h.saved.top])]
    simp only [get_put,ite_true,BitVec.shiftLeft_zero]
    have fr : Frame m (compared (m.put .X0 64000) .X6 64000) [.X0] := (Frame.refl.put (by decide)).cmp
    obtain ⟨t,run,ctx,out,tag⟩ := noPending (h.keep fr) (val.frame fr) (gas+9)
    exact ⟨gas+9,t,by omega,run,ctx,out,tag⟩
  | inner base kind =>
    have ne : opcode kind ≠ 45 ∧ ¬ (32 ≤ (opcode kind).toNat ∧ (opcode kind).toNat < 37) := by
      cases kind with
      | none => decide
      | some k => cases k <;> decide
    obtain ⟨g,t,left,run,ctx,out,_⟩ := checkTag h val ne.1 (gas+1)
    rw [ite_eq_right ne.2] at run
    obtain ⟨k,rfl⟩ := splitGas g 1
    obtain ⟨u,last,ctx',out',tag⟩ := noPending ctx out k
    exact ⟨k,u,by omega,run.trans last,ctx',out',tag⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
