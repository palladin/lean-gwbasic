import GWBasic.Proofs.Interactive.Control.Tag
import GWBasic.Proofs.Interactive.Keywords

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token Keyword Value)

variable {m : CPU.State} {stop : Nat} {xs : Code} {x : Token} {k : Keyword}

/-- Only keyword tokens can carry the corresponding high byte. -/
theorem tag_keyword (ok : Store.CodeOK (x :: xs)) :
    Store.tag x = keywordByte k ↔ x = .keyword k := by
  have high := high_keyword k
  cases x with
  | keyword other => exact ⟨fun h => congrArg Token.keyword (keywordByte_injective h),
      fun h => congrArg keywordByte (Token.keyword.inj h)⟩
  | char c =>
    simp only [reduceCtorEq,iff_false]
    intro eq
    rw [← eq,show Store.tag (.char c) = c.toNat.toUInt8 by rfl,Store.printable_byte (ok c (by simp))] at high
    have := (ok c (by simp)).2
    omega
  | numeric value =>
    cases value <;> simp only [reduceCtorEq,iff_false] <;> intro eq <;> rw [← eq] at high <;>
      simp [Store.tag,tokenBytes,Value.kind] at high
  | hex | octal =>
    simp only [reduceCtorEq,iff_false]
    intro eq; rw [← eq] at high; contradiction

theorem head_keyword (ok : Store.CodeOK xs) :
    head xs = keywordByte k ↔ ∃ tail, xs = .keyword k :: tail := by
  cases xs with
  | nil =>
    simp only [reduceCtorEq,exists_false,iff_false]
    intro eq
    have := high_keyword k
    rw [← eq] at this
    contradiction
  | cons x xs => rw [head_cons, tag_keyword ok]; simp

verify_pc L.skipToken .. L.readToken_8

private theorem payload {b : UInt8} (tag : m.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.skipToken m = exec g pc%L.readToken t ∧
      Frame m t [.X4] ∧ t.get .X4 = m.get .X4 + .ofNat 64 (1+Store.width b) := by
  execute_pc L.skipToken .. L.skipToken_8
  by_cases int : b = 28
  · subst b
    rw [ite_eq_right (by simp [compared_eq,get_put,tag,CPU.widen])]
    execute_pc L.skipToken_12 .. L.skipToken_16
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,BitVec.add_assoc,Store.width]
  rw [ite_eq_left (by simp [compared_eq,get_put,tag]; exact mt (Scan.byte_eq (v := 28)).mp int)]
  execute_pc L.skipTokenSingle .. L.skipTokenSingle_4
  by_cases one : b = 29
  · subst b
    rw [ite_eq_right (by simp [compared_eq,get_compared,get_put,tag,CPU.widen])]
    execute_pc L.skipTokenSingle_8 .. L.skipTokenSingle_12
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,BitVec.add_assoc,Store.width]
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,tag]; exact mt (Scan.byte_eq (v := 29)).mp one)]
  execute_pc L.skipTokenDouble .. L.skipTokenDouble_4
  by_cases two : b = 31
  · subst b
    rw [ite_eq_right (by simp [compared_eq,get_compared,get_put,tag,CPU.widen])]
    execute_pc L.skipTokenDouble_8 .. L.skipTokenDouble_8
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    simp [get_put,get_compared,BitVec.add_assoc,Store.width]
  rw [ite_eq_left (by simp [compared_eq,get_compared,get_put,tag]; exact mt (Scan.byte_eq (v := 31)).mp two)]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  simp [get_compared,get_put,Store.width,int,one,two]

theorem readToken (buf : Buffer stop xs m) (ptr : m.get .X4 = .ofNat 64 (address stop xs))
    (gas : Nat) :
    ∃ t, exec (gas+3) pc%L.readToken m = exec gas (CPU.returnPC m .X30) t ∧
      Frame m t [.X27,.X1] ∧ Cursor stop xs t := by
  execute_pc L.readToken .. L.readToken_8
  simp only [get_put,ite_true,read_put,ptr,small_mask buf.fits,buf.read]
  refine ⟨(m.put .X27 (.ofNat 64 (address stop xs))).put .X1 (CPU.widen (head xs)),?_,?_,?_⟩
  · simp [CPU.returnPC,get_put]
  · keep_registers
  exact ⟨buf.keep rfl,by simp [get_put,ptr],by simp [get_put]⟩

/-- Step over a complete token, including the 2, 4 or 8 payload bytes
of a packed literal. A zero or keyword byte in that payload is data. -/
theorem skipToken (cur : Cursor stop (x :: xs) m) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+11) pc%L.skipToken (m.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame m t [.X30,.X4,.X27,.X1] ∧ Cursor stop xs t := by
  let a := m.put .X30 pc.toUInt64.toBitVec
  have call : Frame m a [.X30] := Frame.refl.put (by decide)
  have tag := (cur.keep call).val
  rw [head_cons] at tag
  obtain ⟨k,u,left,step,fr,ptr⟩ := payload tag (gas+3)
  have pos : u.get .X4 = .ofNat 64 (address stop xs) := by
    rw [ptr,(cur.keep call).ptr,← cur.toBuffer.step,(Store.tag_ok cur.ok).2.1,← BitVec.ofNat_add]
  obtain ⟨j,rfl⟩ := splitGas k 3
  obtain ⟨t,run,ft,next⟩ := readToken (cur.toBuffer.tail.keep (fr.mem.trans call.mem)) pos j
  rw [show CPU.returnPC u .X30 = pc by unfold CPU.returnPC; rw [fr.reg _ (by decide)]; simp [a,get_put]] at run
  exact ⟨j,t,by omega,step.trans run,
    ((call.weaken (by decide)).trans (fr.weaken (by decide))).trans (ft.weaken (by decide)),next⟩

end GWBasic.Proofs.Interactive.Entry.Flow
