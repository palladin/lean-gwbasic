import GWBasic.Proofs.Interactive.Expression.Context

/-! Unlike the inlined space loops, nextChar branches backwards and
returns directly to its caller. The adjusted cursor is a token suffix. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}

variable {cap : Nat}

verify_pc L.nextChar .. L.skipSpace_16

private theorem inspectByte (h : Buffer stop xs m cap)
    (ptr : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.skipSpace m = exec gas (if head xs = 32 then pc%L.nextChar else pc%L.skipSpace_16) t ∧
      Frame m t [.X27,.X1] ∧ Cursor stop xs t cap := by
  let a := inspect m
  have val : a.get .X1 = CPU.widen (head xs) := by
    simp [a, inspect, get_compared, get_put, ptr, small_mask h.fits, h.read]
  have fr : Frame m a [.X27,.X1] := ((Frame.refl.put (by decide)).put (by decide)).cmp
  refine ⟨a, ?_, fr, h.keep fr.mem, (fr.reg _ (by decide)).trans ptr, val⟩
  execute_pc L.skipSpace .. L.skipSpace_12
  rw [get_put, ite_eq_left rfl, read_put]
  change exec gas (if a.equal then pc%L.nextChar else pc%L.skipSpace_16) a = _
  have eq : a.equal = true ↔ head xs = 32 := by
    change (a.get .X1 == 32) = true ↔ _
    rw [val, beq_iff_eq]
    exact Scan.byte_eq (v := 32)
  simp only [eq]

theorem advanceByte (h : Buffer stop (x :: xs) m cap)
    (ptr : m.get .X4 = .ofNat 64 (address stop (x :: xs))) (one : (tokenBytes x).length = 1) :
    (m.put .X4 (m.get .X4+1)).get .X4 = .ofNat 64 (address stop xs) := by
  rw [get_put, ite_eq_left rfl, h.nextPtr ptr one]

theorem skip {xs : Code} {m : CPU.State} (h : Buffer stop xs m cap) (ptr : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ t, exec (gas+5+leading (packed xs)*5) pc%L.skipSpace m = exec gas (CPU.returnPC m .X30) t ∧
      Frame m t scanRegs ∧ Cursor stop (spaces xs) t cap := by
  by_cases space : head xs = 32
  · obtain ⟨ys, rfl⟩ := (head_space h.ok).mp space
    have le : leading (packed (.char ' ' :: ys)) = leading (packed ys)+1 := by
      simp [leading, packed, tokenBytes]
    obtain ⟨a, run, fr, cur⟩ := inspectByte h ptr (gas+5+leading (packed ys)*5+1)
    rw [ite_eq_left space] at run
    let b := a.put .X4 (a.get .X4+1)
    have fb : Frame m b scanRegs := (fr.weaken (by decide)).put (by decide)
    obtain ⟨t, after, ft, next⟩ := skip (m := b) ((h.suffix (List.suffix_cons _ _)).keep fb.mem)
      (advanceByte cur.toBuffer cur.ptr rfl) gas
    rw [fb.ret] at after
    rw [le, show gas+5+(leading (packed ys)+1)*5 = gas+5+leading (packed ys)*5+1+4 by omega,
      run, more (step%L.nextChar _), after, show spaces (.char ' ' :: ys) = spaces ys from rfl]
    exact ⟨t, rfl, fb.trans ft, next⟩
  have same := spaces_eq space
  have empty := leading_size h.ok
  rw [same] at empty
  obtain ⟨t, run, fr, cur⟩ := inspectByte h ptr (gas+1)
  rw [ite_eq_right space] at run
  rw [show gas+5+leading (packed xs)*5 = gas+1+4 by omega, run, more (step%L.skipSpace_16 _), fr.ret, same]
  exact ⟨t, rfl, fr.weaken (by decide), cur⟩
termination_by xs.length
decreasing_by subst_vars; simp_all only [List.length_cons]; omega

theorem next (h : Buffer stop (x :: xs) m cap)
    (ptr : m.get .X4 = .ofNat 64 (address stop (x :: xs))) (one : (tokenBytes x).length = 1)
    (gas : Nat) :
    ∃ t, exec (gas+5+leading (packed xs)*5+1) pc%L.nextChar m = exec gas (CPU.returnPC m .X30) t ∧
      Frame m t scanRegs ∧ Cursor stop (spaces xs) t cap := by
  have fr : Frame m (m.put .X4 (m.get .X4+1)) scanRegs := Frame.refl.put (by decide)
  obtain ⟨t, step, ft, cur⟩ := skip ((h.suffix (List.suffix_cons _ _)).keep fr.mem)
    (advanceByte h ptr one) gas
  rw [fr.ret] at step
  exact ⟨t, (more (step%L.nextChar _)).trans step, fr.trans ft, cur⟩

abbrev nextRegs : List XReg := .X30 :: scanRegs

theorem nextCall (h : Buffer stop (x :: xs) m cap)
    (ptr : m.get .X4 = .ofNat 64 (address stop (x :: xs))) (one : (tokenBytes x).length = 1)
    (pc : Int64) (gas : Nat) :
    ∃ t, exec (gas+5+leading (packed xs)*5+1) pc%L.nextChar (m.put .X30 pc.toUInt64.toBitVec) =
      exec gas pc t ∧ Frame m t nextRegs ∧ Cursor stop (spaces xs) t cap := by
  have fr : Frame m (m.put .X30 pc.toUInt64.toBitVec) [.X30] := Frame.refl.put (by decide)
  obtain ⟨t, step, ft, cur⟩ := next (h.keep fr.mem) ((fr.reg _ (by decide)).trans ptr) one gas
  rw [show CPU.returnPC (m.put .X30 pc.toUInt64.toBitVec) .X30 = pc by
    unfold CPU.returnPC; rw [get_put, ite_eq_left rfl]] at step
  exact ⟨t, step, (fr.weaken (by decide)).trans (ft.weaken (by decide)), cur⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
