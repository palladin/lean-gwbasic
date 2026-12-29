import GWBasic.Proofs.Interactive.Expression.Next

/-! The operator stack in the linked atom routine. Each push consumes
at least one token. A pop reads only the last byte pushed. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {b : UInt8}

verify_pc L.pushOperator .. L.unaryNext_4
verify_pc L.popOperator .. L.popOperator_28
verify_pc L.returnNumber

theorem unaryNext (h : Buffer stop (x :: xs) m)
    (ptr : m.get .X4 = .ofNat 64 (address stop (x :: xs))) (one : (tokenBytes x).length = 1)
    (gas : Nat) :
    ∃ t, exec (gas+1+5+leading (packed xs)*5+2) pc%L.unaryNext m = exec gas pc%L.unary t ∧
      Frame m t nextRegs ∧ Cursor stop (spaces xs) t := by
  obtain ⟨t, run, fr, cur⟩ := nextCall h ptr one pc%L.unaryNext_4 (gas+1)
  change exec (gas+1+5+leading (packed xs)*5+1) pc%L.nextChar (m.put .X30 pc%L.unaryNext_4) = _ at run
  rw [more (step%L.unaryNext _), run, more (step%L.unaryNext_4 _)]
  exact ⟨t, rfl, fr, cur⟩

private theorem writeOp (top : m.get .X6 = .ofNat 64 n) (fit : n < 65536)
    (val : m.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ t, exec (gas+3) pc%L.pushOperator m = exec gas pc%L.unaryNext t ∧
      Frame (m.write (.ofNat 64 n) b) t [.X6,.X27] ∧ t.get .X6 = .ofNat 64 (n+1) := by
  execute_pc L.pushOperator .. L.pushOperator_8
  simp only [get_put, ite_true, get_write, top, small_mask fit, val, byte_widen, reduceCtorEq, ite_false]
  refine ⟨_, rfl, ?_, ?_⟩
  · have fr : Frame (m.write (.ofNat 64 n) b) ((m.put .X27 (.ofNat 64 n)).write (.ofNat 64 n) b)
        [.X6,.X27] := ⟨rfl, (Frame.refl.put (s := m) (r := .X27) (by decide : XReg.X27 ∈ [XReg.X6,.X27])).reg⟩
    exact fr.put (by decide)
  · rw [get_put, ite_eq_left rfl, BitVec.ofNat_add]; rfl

theorem push (h : Context s p stop st (x :: xs) m) (init : Init m)
    (one : (tokenBytes x).length = 1) (ordinary : Lexical.stepMode .code x = .code)
    (op : Frame m t [.X1]) (val : t.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ u, exec (gas+1+5+leading (packed xs)*5+5) pc%L.pushOperator t = exec gas pc%L.unary u ∧
      Context s p stop (st.push b) (spaces xs) u ∧ Init u := by
  have room := h.room
  rw [weight_cons, capacity] at room
  have pos := token_pos x
  let i := 64000 + st.ops.length
  have fit : i < 65536 := by unfold i; omega
  obtain ⟨a, run, fr, top⟩ := writeOp ((op.reg _ (by decide)).trans h.saved.top) fit val
    (gas+1+5+leading (packed xs)*5+2)
  let w := m.write (.ofNat 64 i) b
  have fa : Frame w a [.X1,.X6,.X27] := by
    have first : Frame w (t.write (.ofNat 64 i) b) [.X1] :=
      ⟨by simp [CPU.State.write, w, op.mem], op.reg⟩
    exact (first.weaken (by decide)).trans (fr.weaken (by decide))
  have buf := h.cur.toBuffer
  have after : Buffer stop (x :: xs) w := by
    apply buf.preserve
    intro j ds mem low high
    exact mem.write (by omega) fit (.inr (by unfold i at *; omega))
  obtain ⟨u, step, fu, cur⟩ := unaryNext (after.keep fa.mem)
    ((fa.reg _ (by decide)).trans h.cur.ptr) one gas
  have all : Frame w u [.X1,.X6,.X27,.X30,.X4] :=
    (fa.weaken (by decide)).trans (fu.weaken (by decide))
  have a0 := h.status.active
  have base : Status s p stop w :=
    ⟨⟨a0.valid, a0.stored.scratch fit (.inr (by unfold i; omega)) b, a0.limit, a0.width,
      a0.column, a0.direct, a0.frames.scratch (by unfold i; omega) fit b, a0.location⟩, h.status.place.keep rfl rfl, h.status.source⟩
  have before : Init w := ⟨init.sign, init.value, init.kind, init.exponent⟩
  refine ⟨u, run.trans step, ⟨base.keep all, cur, (h.shape.tail ordinary).spaces,
      spaces_twice _, ?_, ?_⟩, before.keep all⟩
  · refine ⟨(h.saved.bytes.push fit b).same all.mem, ?_, ?_,
      (all.reg _ (by decide)).trans h.saved.dest, (all.reg _ (by decide)).trans h.saved.back⟩
    · intro j bs mem hi
      exact ((h.saved.low mem hi).write (by omega) fit (.inr (by unfold i; omega)) (b := b)).same all.mem
    rw [fu.reg _ (by decide), top]
    simp [Stack.push, Nat.add_assoc]
  · have := weight_le (show spaces xs <:+ xs from List.dropWhile_suffix _)
    simp only [Stack.push, List.length_append, List.length_singleton, capacity]; omega

private theorem readOp (top : m.get .X6 = .ofNat 64 (n+1)) (fit : n < 65536) (lo : 64000 ≤ n)
    (byte : m.read (.ofNat 64 n) = b) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.popOperator m = exec gas (if b = 45 then pc%L.negate else pc%L.popOperator_32) t ∧
      Frame m t [.X0,.X6,.X27,.X8] ∧ t.get .X6 = .ofNat 64 n ∧ t.get .X8 = CPU.widen b := by
  execute_pc L.popOperator .. L.popOperator_8
  have ne : m.get .X6 ≠ 64000#64 := by
    rw [top, ne_eq, ← BitVec.toNat_inj]; simp; omega
  rw [ite_eq_right (by simp [compared_eq, get_put, ne])]
  execute_pc L.popOperator_12 .. L.popOperator_28
  have dec : m.get .X6 - 1 = .ofNat 64 n := by
    rw [top, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have test : (CPU.widen b == 45) = true ↔ b = 45 := beq_iff_eq.trans (Scan.byte_eq (v := 45))
  simp only [compared_eq, get_compared, get_put, read_put, read_compared, ite_true, reduceCtorEq,
    ite_false, dec, small_mask fit, byte, test]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_compared, get_put]

theorem pop (h : Context s p stop (st.push b) xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+8) pc%L.popOperator m = exec gas (if b = 45 then pc%L.negate else pc%L.popOperator_32) t ∧
      Context s p stop st xs t ∧ Holds t v ∧ t.get .X8 = CPU.widen b := by
  have room := h.room
  simp only [Stack.push, List.length_append, List.length_singleton, capacity] at room
  have ptr : m.get .X6 = .ofNat 64 (64000+st.ops.length+1) := by
    rw [h.saved.top]; simp [Stack.push, Nat.add_assoc]
  obtain ⟨stored, byte⟩ := bytesAt.append.mp h.saved.bytes
  obtain ⟨t, run, fr, top, op⟩ := readOp ptr (by omega) (by omega) (bytesAt.cons.mp byte).1 gas
  refine ⟨t, run, ⟨h.status.keep fr, h.cur.keep fr, h.shape, h.free,
    ⟨stored.same fr.mem, Protected.keep h.saved.low fr, top, (fr.reg _ (by decide)).trans h.saved.dest,
      (fr.reg _ (by decide)).trans h.saved.back⟩, ?_⟩, val.frame fr, op⟩
  unfold capacity; omega

theorem done {initial : CPU.State} {dst : Word} {back : Int64}
    (h : Context s p stop ⟨[], dst, back, initial⟩ xs m) (val : Holds m v) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.popOperator m = exec gas back t ∧ Status s p stop t ∧ Cursor stop xs t ∧
      Holds t v ∧ t.get .X2 = dst ∧ Protected initial t := by
  execute_pc L.popOperator .. L.popOperator_8
  rw [ite_eq_left (by simp [compared_eq, get_put, h.saved.top]), more (step%L.returnNumber _)]
  let a := compared (m.put .X0 64000) .X6 64000
  have fr : Frame m a [.X0] := (Frame.refl.put (by decide)).cmp
  refine ⟨a, ?_, h.status.keep fr, h.cur.keep fr, val.frame fr, (fr.reg _ (by decide)).trans h.saved.dest,Protected.keep h.saved.low fr⟩
  have link : CPU.returnPC a .X28 = back := by
    unfold CPU.returnPC
    rw [fr.reg _ (by decide), h.saved.back]
  simp only [get_put, ite_true, BitVec.shiftLeft_zero]
  change exec gas (CPU.returnPC a .X28) a = _
  rw [link]

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
