import GWBasic.Proofs.Interactive.Expression.Save
import GWBasic.Proofs.Interactive.Addition.Reduce
import GWBasic.Proofs.Interactive.Packed.ReadFloat

/-! Restore the last infix frame. Keep the right operand in X3, X5, X7 and X16 across the call to readPacked. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces Op)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : Op}

open Arithmetic (Other)
variable {left right : Value} {k : NumericType}

verify_pc L.sumReduce .. L.sumReduce_48

private theorem park (h : Holds m right) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.sumReduce m = exec gas pc%L.sumReduce_16 t ∧
      Frame m t [.X3,.X5,.X7,.X16] ∧ Other t right := by
  execute_pc L.sumReduce .. L.sumReduce_12
  simp only [get_put,reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,?_,?_,?_,?_⟩
  · keep_registers
  · simp [get_put,h.1]
  · simp [get_put,h.width_eq]
  · intro non
    simp only [get_put,reduceCtorEq,ite_false,ite_true]
    cases right with
    | integer => exact False.elim (non rfl)
    | single | double => exact Number.exponent h.2
  · simp only [get_put,ite_true]
    cases right with
    | integer => exact h.2.2
    | single | double => exact Number.mantissa h.2

private abbrev restoreRegs : List XReg := [.X6,.X8,.X15,.X19,.X27]

private theorem readTags (pos : m.get .X6 = .ofNat 64 (n+bytes k+3))
    (size : m.read (.ofNat 64 (n+bytes k)) = (bytes k).toUInt8)
    (oper : m.read (.ofNat 64 (n+bytes k+1)) = byte op)
    (fit : n+bytes k+3 ≤ 65536) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.sumReduce_16 m = exec gas pc%L.sumReduce_48 t ∧
      Frame m t restoreRegs ∧ t.get .X6 = .ofNat 64 n ∧ t.get .X19 = .ofNat 64 n ∧
      t.get .X15 = width k ∧ t.get .X8 = opWord op := by
  have two : m.get .X6 - 2 = .ofNat 64 (n+bytes k+1) := by
    rw [pos,show n+bytes k+3 = n+bytes k+1+2 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have one : BitVec.ofNat 64 (n+bytes k+1) - 1 = .ofNat 64 (n+bytes k) := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have code : CPU.widen (bytes k).toUInt8 = width k := by cases k <;> rfl
  have back : BitVec.ofNat 64 (n+bytes k) - width k = .ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have fits : n+bytes k+1 < 65536 := by omega
  have fits' : n+bytes k < 65536 := by omega
  execute_pc L.sumReduce_16 .. L.sumReduce_44
  simp only [get_put,read_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    two,one,small_mask fits,small_mask fits',size,oper,code,back]
  refine ⟨_,rfl,?_,?_,?_,?_,?_⟩
  · keep_registers
  all_goals simp [get_put,opWord]

theorem restore (h : Context s p stop (st.save left op) xs m) (val : Holds m right)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+70) pc%L.sumReduce m = exec g pc%L.sumReduce_52 t ∧
      Context s p stop st xs t ∧ Holds t left ∧ Other t right ∧ t.get .X8 = opWord op := by
  obtain ⟨b,step,fr,other⟩ := park val (gas+66)
  have before := h.keep fr
  have room := before.room
  simp only [Stack.save,List.length_append,pending_length,capacity] at room
  let i := 64000 + st.ops.length
  have fit : i+bytes left.kind+3 ≤ 65536 := by unfold i;omega
  have top : b.get .X6 = .ofNat 64 (i+bytes left.kind+3) := by
    rw [before.saved.top]; simp [Stack.save,pending_length,i,Nat.add_assoc]
  obtain ⟨stack,data⟩ := bytesAt.append.mp before.saved.bytes
  obtain ⟨buf,tag⟩ := bytesAt.append.mp data
  rw [payload_length] at tag
  obtain ⟨len,tail⟩ := bytesAt.cons.mp tag
  obtain ⟨c,load,fc,ptr,addr,code,oper⟩ := readTags top len (bytesAt.cons.mp tail).1 fit (gas+58)
  have packed : bytesAt c i (valueBytes (storageValue left)) := buf.same fc.mem
  obtain ⟨g,t,fuel,go,ft,_,result⟩ := Packed.readCall gas pc%L.sumReduce_52
    (by rw [storageValue_kind];omega) (by rw [storageValue_kind];exact code) addr packed
  have call : exec (gas+57) pc%L.readPacked (c.put .X30 pc%L.sumReduce_52) = _ := segment_exec go
  rw [step,load,more (step%L.sumReduce_48 _),call]
  have stack' : Context s p stop st xs c := by
    refine ⟨before.status.keep fc,before.cur.keep fc,before.shape,before.free,
      ⟨stack.same fc.mem,Protected.keep before.saved.low fc,ptr,(fc.reg _ (by decide)).trans before.saved.dest,
        (fc.reg _ (by decide)).trans before.saved.back⟩,?_⟩
    unfold capacity; omega
  exact ⟨g,t,by omega,rfl,stack'.keep ft,(Conversion.storage left).mp result,(other.frame fc).frame ft,
    (ft.reg _ (by decide)).trans oper⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
