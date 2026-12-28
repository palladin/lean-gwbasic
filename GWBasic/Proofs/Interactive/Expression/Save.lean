import GWBasic.Proofs.Interactive.Expression.Peek
import GWBasic.Proofs.Interactive.Assignment.Write
import GWBasic.Proofs.Interactive.Addition.Operands
import GWBasic.Proofs.Interactive.Store.Region

/-! A pending binary operator saves its left operand in the same packed format as a variable. Width, operator and a zero tag follow it. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces BinaryOp)
open Spec.Parser (operand factor expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : BinaryOp}

open Arithmetic (byte opWord)

def payload (v : Value) := valueBytes (storageValue v)
def pending (v : Value) (op : BinaryOp) := payload v ++ [(bytes v.kind).toUInt8, byte op, 0]
def Stack.save (st : Stack) (v : Value) (op : BinaryOp) :=
  {st with ops := st.ops ++ pending v op}

theorem payload_length (v : Value) : (payload v).length = bytes v.kind := by
  rw [payload,Packed.size,storageValue_kind]

theorem pending_length (v : Value) (op : BinaryOp) :
    (pending v op).length = bytes v.kind + 3 := by simp [pending,payload_length]

verify_pc L.sumPush .. L.sumPush_64

private abbrev savedRegs : List XReg := [.X6,.X15,.X23,.X30] ++ clobbered

private def putByte (m : CPU.State) (r : XReg) :=
  let addr := mask (m.get .X6)
  ((m.put .X27 addr).write addr (CPU.byte (m.get r))).put .X6 (m.get .X6 + 1)

private theorem store (pos : m.get .X6 = .ofNat 64 n) (fits : n < 65536) (r : XReg) :
    Writes m (putByte m r) n [CPU.byte (m.get r)] [.X6,.X27] ∧
      (putByte m r).get .X6 = .ofNat 64 (n+1) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [putByte,pos,small_mask fits]; rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hq
    simp [putByte,get_put,get_write,Ne.symm hq.1,Ne.symm hq.2]
  · simp [putByte,get_put,pos,BitVec.ofNat_add]

private theorem tags {k : NumericType} (pos : m.get .X6 = .ofNat 64 n)
    (fits : n+3 ≤ 65536) (code : m.get .X15 = width k) (oper : m.get .X1 = opWord op)
    (gas : Nat) :
    ∃ t, exec (gas+14) pc%L.sumPush_12 m = exec gas pc%L.unaryNext t ∧
      Writes m t n [(bytes k).toUInt8,byte op,0] savedRegs ∧
      t.get .X6 = .ofNat 64 (n+3) ∧ Init t := by
  obtain ⟨first,r1⟩ := store pos (by omega) .X15
  obtain ⟨second,r2⟩ := store r1 (by omega) .X1
  let a := (putByte (putByte m .X15) .X1).put .X23 0
  have zero : Frame (putByte (putByte m .X15) .X1) a [.X23] := Frame.refl.put (by decide)
  obtain ⟨third,r3⟩ := store ((zero.reg _ (by decide)).trans r2) (by omega) .X23
  have endTag : CPU.byte (a.get .X23) = 0 := by simp [a,get_put]; rfl
  have sizeTag : CPU.byte (m.get .X15) = (bytes k).toUInt8 := by rw [code]; cases k <;> rfl
  rw [sizeTag] at first
  rw [first.reg _ (by decide),oper,opWord,byte_widen] at second
  rw [endTag] at third
  have ww : Writes m (putByte a .X23) n [(bytes k).toUInt8,byte op,0] savedRegs :=
    ((first.weaken (more := savedRegs) (by decide)).join (second.weaken (by decide))).join
      ((third.weaken (by decide)).before (zero.weaken (by decide)))
  execute_pc L.sumPush_12 .. L.sumPush_64
  simp only [get_put,get_write,ite_true,reduceCtorEq,ite_false]
  let t := (((putByte a .X23).put .X17 0).put .X15 2).put .X14 0
  have fr : Frame (putByte a .X23) t [.X17,.X15,.X14] := by unfold t; keep_registers
  refine ⟨t,?_,ww.after (fr.weaken (by decide)),(fr.reg _ (by decide)).trans r3,?_⟩
  · simp only [t,a,putByte,get_put,get_write,ite_true,reduceCtorEq,ite_false]
  · constructor <;> simp [t,a,putByte,get_put,get_write]

private theorem writeFrame (val : Holds m v) (pos : m.get .X6 = .ofNat 64 n)
    (oper : m.get .X1 = opWord op) (fits : n+bytes v.kind+3 ≤ 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+97) pc%L.sumPush m = exec g pc%L.unaryNext t ∧
      Writes m t n (pending v op) savedRegs ∧
      t.get .X6 = .ofNat 64 (n+(pending v op).length) ∧ Init t := by
  let a := (m.put .X19 (m.get .X6)).put .X30 pc%L.sumPush_8
  have link : Frame m a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨g,b,fuel,wr,run⟩ := writeValue (val.frame link) (a := n)
    (by simp [a,get_put,pos]) (by omega) (gas+15)
  rw [show CPU.returnPC a .X30 = pc%L.sumPush_8 by simp [CPU.returnPC,a,get_put]; rfl] at run
  obtain ⟨j,rfl⟩ := splitGas g 15
  let c := b.put .X6 (b.get .X6 + b.get .X15)
  have fc : Frame b c [.X6] := Frame.refl.put (by decide)
  have prior : Writes m c n (payload v) (.X6 :: .X30 :: clobbered) :=
    ((wr.weaken (by decide)).before (link.weaken (by decide))).after (fc.weaken (by decide))
  have top : c.get .X6 = .ofNat 64 (n+bytes v.kind) := by
    have top := (wr.reg .X6 (by decide)).trans ((link.reg _ (by decide)).trans pos)
    have len := (wr.reg .X15 (by decide)).trans ((link.reg _ (by decide)).trans val.width_eq)
    simp [c,get_put,top,len,width,BitVec.ofNat_add]
  obtain ⟨t,go,app,ptr,init⟩ := tags top fits ((prior.reg _ (by decide)).trans val.width_eq)
    ((prior.reg _ (by decide)).trans oper) j
  execute_pc L.sumPush .. L.sumPush_4
  change ∃ g t, gas ≤ g ∧ exec (gas+95) pc%L.writePacked a = exec g pc%L.unaryNext t ∧ _
  rw [run,more (step%L.sumPush_8 _),BitVec.shiftLeft_zero]
  refine ⟨j,t,by omega,go,?_,?_,init⟩
  · apply (prior.weaken (by decide : _ ⊆ savedRegs)).join
    rw [payload_length]; exact app
  · rw [pending_length,← Nat.add_assoc,ptr]

private theorem statusFill {bs : List UInt8} (h : Status s p stop m)
    (lo : 64000 ≤ n) (hi : n+bs.length ≤ 65536) :
    Status s p stop {m with mem := fill m.mem n bs} := by
  induction bs generalizing m n with
  | nil => exact h
  | cons b bs ih =>
    rw [List.length_cons] at hi
    have a := h.active
    have next : Status s p stop (m.write (.ofNat 64 n) b) :=
      ⟨⟨a.valid,a.stored.scratch (by omega) (.inr (by omega)) b,a.limit,a.width,a.column,
        a.direct,a.location⟩,h.place.keep rfl rfl,h.source⟩
    exact ih (n := n+1) next (by omega) (by omega)

theorem pushSum (h : Context s p stop st (x :: xs) m) (val : Holds m v)
    (oper : m.get .X1 = opWord op) (one : (tokenBytes x).length = 1)
    (ordinary : Lexical.stepMode .code x = .code)
    (space : st.ops.length + 12 + 6*weight xs ≤ 6*capacity) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+105+leading (packed xs)*5) pc%L.sumPush m = exec g pc%L.unary t ∧
      Context s p stop (st.save v op) (spaces xs) t ∧ Init t := by
  let i := 64000 + st.ops.length
  have bound := Packed.size_le v.kind
  unfold capacity at space
  have fit : i + bytes v.kind + 3 ≤ 65536 := by unfold i; omega
  obtain ⟨g,u,fuel,run,wr,ptr,init⟩ := writeFrame val h.saved.top oper fit
    (gas+1+5+leading (packed xs)*5+2)
  obtain ⟨j,eq⟩ : ∃ j, g = j+1+5+leading (packed xs)*5+2 :=
    ⟨g-(8+leading (packed xs)*5),by omega⟩
  subst g
  have fits : i + (pending v op).length ≤ 65536 := by rw [pending_length]; omega
  let w := {m with mem := fill m.mem i (pending v op)}
  have fw : Frame w u savedRegs := ⟨wr.mem,wr.reg⟩
  have state := (statusFill (n := i) h.status (by unfold i;omega) fits).keep fw
  have buf := h.cur.toBuffer
  have after : Buffer stop (x :: xs) u := by
    refine ⟨buf.ok,buf.bound,buf.lo,buf.hi,wr.preserve fits buf.bytes ?_ (.inl ?_)⟩
    all_goals
      rw [List.length_append,List.length_singleton,← Nat.add_assoc,buf.endAt]
      have := buf.hi
      omega
  obtain ⟨t,step,fr,cur⟩ := unaryNext after ((wr.reg _ (by decide)).trans h.cur.ptr) one j
  have bytesSaved : bytesAt u 64000 (st.ops ++ pending v op) := by
    exact bytesAt.append.mpr ⟨wr.preserve fits h.saved.bytes (by unfold i at fits;omega)
      (.inl (Nat.le_refl _)),wr.bytes fits⟩
  rw [show gas+105+leading (packed xs)*5 = gas+1+5+leading (packed xs)*5+2+97 by omega,run,step]
  refine ⟨j,t,by omega,rfl,⟨state.keep fr,cur,(h.shape.tail ordinary).spaces,spaces_twice _,
    ⟨bytesSaved.same fr.mem,?_,(fr.reg _ (by decide)).trans ((wr.reg _ (by decide)).trans h.saved.dest),
      (fr.reg _ (by decide)).trans ((wr.reg _ (by decide)).trans h.saved.back)⟩,?_⟩,init.keep fr⟩
  · rw [fr.reg _ (by decide),ptr]
    simp [Stack.save,Nat.add_assoc]
  · have := weight_le (show spaces xs <:+ xs from List.dropWhile_suffix _)
    simp only [Stack.save, List.length_append, pending_length, capacity]; omega

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
