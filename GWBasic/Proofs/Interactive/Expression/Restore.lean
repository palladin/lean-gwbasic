import GWBasic.Proofs.Interactive.Expression.Save
import GWBasic.Proofs.Interactive.Addition.Reduce
import GWBasic.Proofs.Interactive.Packed.ReadFloat

/-! Restore the last infix frame. Keep the right operand in X3, X5, X7 and X16 across the call to readPacked. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces BinaryOp)
open Spec.Parser (operand factor expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : BinaryOp}

open Arithmetic (byte opWord Other)
variable {left right : Value} {k : NumericType}

verify_pc L.pendingOp .. L.pendingOp_24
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

private theorem peekTag (h : Context s p stop (st.save left op) xs m)
    (val : Holds m right) (gas : Nat) :
    ∃ t, exec (gas+10) pc%L.atomReady m = exec gas pc%L.pendingOp t ∧
      Context s p stop (st.save left op) xs t ∧ Holds t right := by
  let base := {st with ops := st.ops ++ payload left ++ [(bytes left.kind).toUInt8,byte op]}
  have eq : st.save left op = base.push 0 := by simp [base,Stack.save,Stack.push,pending]
  rw [eq] at h ⊢
  exact peekSum h val gas

/-- An incoming star defers a pending sum. A pending product reduces
even when the next operator is another star. -/
theorem peekFrame (h : Context s p stop (st.save left op) xs m) (val : Holds m right)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+17) pc%L.atomReady m =
        exec g (if head xs = 42 ∧ op ≠ .times then pc%L.sumPush else pc%L.sumReduce) t ∧
      Context s p stop (st.save left op) xs t ∧ Holds t right := by
  obtain ⟨u,run,ctx,out⟩ := peekTag h val (gas+7)
  rw [run]
  execute_pc L.pendingOp .. L.pendingOp_4
  have test : (u.get .X1 == 42) = false ↔ head xs ≠ 42 := by
    rw [ctx.cur.val, beq_eq_false_iff_ne]; exact not_congr (Scan.byte_eq (v := 42))
  simp only [compared_eq,Bool.not_eq_true',test]
  by_cases star : head xs = 42
  case neg =>
    rw [ite_eq_left star,ite_eq_right (fun h => star h.1)]
    have fr : Frame u (compared u .X1 42) [] := Frame.refl.cmp
    exact ⟨_,_,by omega,rfl,ctx.keep fr,out.frame fr⟩
  rw [ite_eq_right (fun ne => ne star)]
  have room := ctx.room
  simp only [Stack.save,List.length_append,pending_length,capacity] at room
  let i := 64000 + st.ops.length + bytes left.kind + 1
  have fit : i < 65536 := by unfold i; omega
  have pos : u.get .X6 - 2 = .ofNat 64 i := by
    have ptr : u.get .X6 = .ofNat 64 (i+2) := by
      rw [ctx.saved.top]; simp [Stack.save,pending_length,i,Nat.add_assoc]
    rw [ptr,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  obtain ⟨_,data⟩ := bytesAt.append.mp ctx.saved.bytes
  obtain ⟨_,tag⟩ := bytesAt.append.mp data
  rw [payload_length] at tag
  have saved : u.read (.ofNat 64 i) = byte op :=
    (bytesAt.cons.mp (bytesAt.cons.mp tag).2).1
  execute_pc L.pendingOp_8 .. L.pendingOp_24
  have oper : (CPU.widen (byte op) == 42) = false ↔ op ≠ .times :=
    beq_eq_false_iff_ne.trans (not_congr Arithmetic.isTimes)
  simp only [compared_eq,get_put,get_compared,read_put,read_compared,ite_true,reduceCtorEq,
    ite_false,pos,small_mask fit,saved,Bool.not_eq_true',oper,star,true_and]
  have frame {t} (fr : Frame u t [.X0,.X27,.X8]) :=
    And.intro (ctx.keep fr) (out.frame fr)
  refine ⟨gas,_,Nat.le_refl _,rfl,frame ?_⟩
  keep_registers

theorem restore (h : Context s p stop (st.save left op) xs m) (val : Holds m right)
    (ready : head xs ≠ 42 ∨ op = .times) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+87) pc%L.atomReady m = exec g pc%L.sumTypes t ∧
      Context s p stop st xs t ∧ Holds t left ∧ Other t right ∧ t.get .X8 = opWord op := by
  obtain ⟨j,a,rest,peek,ctx,out⟩ := peekFrame h val (gas+70)
  rw [ite_eq_right (by grind)] at peek
  obtain ⟨k,rfl⟩ := splitGas j 70
  obtain ⟨b,step,fr,other⟩ := park out (k+66)
  have before := ctx.keep fr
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
  obtain ⟨c,load,fc,ptr,addr,code,oper⟩ := readTags top len (bytesAt.cons.mp tail).1 fit (k+58)
  have packed : bytesAt c i (valueBytes (storageValue left)) := buf.same fc.mem
  obtain ⟨g,t,fuel,go,ft,_,result⟩ := Packed.readCall k pc%L.sumTypes
    (by rw [storageValue_kind];omega) (by rw [storageValue_kind];exact code) addr packed
  have call : exec (k+57) pc%L.readPacked (c.put .X30 pc%L.sumTypes) = _ := segment_exec go
  rw [peek,step,load,more (step%L.sumReduce_48 _),call]
  have stack' : Context s p stop st xs c := by
    refine ⟨before.status.keep fc,before.cur.keep fc,before.shape,before.free,
      ⟨stack.same fc.mem,ptr,(fc.reg _ (by decide)).trans before.saved.dest,
        (fc.reg _ (by decide)).trans before.saved.back⟩,?_⟩
    unfold capacity; omega
  exact ⟨g,t,by omega,rfl,stack'.keep ft,(Conversion.storage left).mp result,(other.frame fc).frame ft,
    (ft.reg _ (by decide)).trans oper⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
