import GWBasic.Proofs.Interactive.Control.Poll

/-! Enter the next stored line, or return to the prompt at the end of
the program. The self-jump entry reuses the loaded origin and X10. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)
open Store (records start)

verify_pc L.beginLine .. L.storedSpace_20

theorem storedSpace : Spaces pc%L.storedSpace pc%L.nextStatement := by
  space_loop step%L.storedSpace step%L.storedSpace_4 step%L.storedSpace_8 step%L.storedSpace_12 step%L.storedSpace_16 step%L.storedSpace_20

variable {s : Spec.State} {loc : Option Nat} {m : CPU.State} {gas : Nat}
  {pre post ls : List Line} {l : Line}

theorem Active.suffix {d} (h : Active s loc m d) (split : s.work.lines = pre ++ ls) :
    m.get .X11 = .ofNat 64 (start pre + (records ls).length) ∧
    start pre + (records ls).length ≤ 61324 ∧ bytesAt m (start pre) (records ls) := by
  have layout : records s.work.lines = records pre ++ records ls := by
    rw [split]; exact List.flatMap_append
  have fits := h.stored.capacity
  rw [← program_size, show s.work.lines.flatMap record = _ from layout, List.length_append] at fits
  have buf := h.stored.listing
  rw [show s.work.lines.flatMap record = _ from layout, bytesAt.append] at buf
  refine ⟨?_, by unfold start; omega, buf.2⟩
  rw [h.limit, start, layout, List.length_append, start, Nat.add_assoc]

theorem Active.recordAt {d} (h : Active s loc m d) (split : s.work.lines = pre ++ l :: post) :
    l.number ≤ 65529 ∧ Source l.body ∧ size l.body ≤ 2295 ∧
    start pre + (record l).length ≤ 61324 ∧ bytesAt m (start pre) (record l) := by
  have mem : l ∈ s.work.lines := by rw [split]; simp
  obtain ⟨_, fits, buf⟩ := h.suffix split
  have eq : records (l :: post) = record l ++ records post := rfl
  rw [eq, List.length_append] at fits
  exact ⟨h.valid.number _ mem, h.valid.source _ mem, h.valid.size _ mem, by omega,
    (bytesAt.append.mp buf).1⟩

theorem restartLine (h : Active s (some l.number) m) (split : s.work.lines = pre ++ l :: post)
    (pos : m.get .X10 = .ofNat 64 (start pre)) (enough : 13777 ≤ gas) :
    Sim (Spec.beginLine .terminal s (l :: post)) (exec gas pc%L.restartLine m) := by
  obtain ⟨_, src, len, fit, buf⟩ := h.recordAt split
  rw [record, List.append_assoc, bytesAt.append] at buf
  rw [Store.record_length] at fit
  change start pre + (3+size l.body) ≤ 61324 at fit
  have lo : 1024 ≤ start pre := Nat.le_add_right _ _
  have mem := Buffer.atStart (Store.source_ok src) len (by omega : 1024 ≤ start pre+2)
    (by omega) buf.2 (.inl (by omega))
  have lead : leading (packed l.body) ≤ size l.body := leading_le _
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+4+leading (packed l.body)*6+1 :=
    ⟨gas-(5+leading (packed l.body)*6), by omega⟩
  let a := m.put .X4 (m.get .X10+2)
  have fr : Frame m a [.X27, .X1, .X4] := Frame.refl.put (by decide)
  have initial : a.get .X4 = .ofNat 64 (address (start pre+2+size l.body) l.body) := by
    simp [a, get_put, pos, address, BitVec.ofNat_add]
  obtain ⟨t, step, keep, cursor⟩ := Cursor.skip storedSpace k (mem.keep fr.mem) initial
  have frame := fr.trans keep
  have last : start pre + (record l).length = start pre+2+size l.body+1 := by
    rw [Store.record_length]; unfold Store.body size packed; omega
  have point : Point s ⟨some l.number, l.body, post⟩ _ t :=
    ⟨⟨h.keep frame, .stored split ((frame.reg _ (by decide)).trans pos) last, .first src⟩, cursor⟩
  rw [more (step%L.restartLine _), step]
  exact nextStatement point (by omega)

theorem enterRecord (h : Active s loc m) (split : s.work.lines = pre ++ l :: post)
    (pos : m.get .X10 = .ofNat 64 (start pre)) (num : m.get .X5 = .ofNat 64 l.number)
    (enough : 13779 ≤ gas) :
    Sim (Spec.beginLine .terminal s (l :: post)) (exec gas pc%L.enterRecord m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  let a := (m.put .X12 (m.get .X5)).put .X24 1
  have fr : Frame m a [.X12, .X24] := by unfold a; keep_registers
  have limit := (fr.reg .X11 (by decide)).trans h.limit
  have stored := transfer h.stored fr.mem (fr.reg _ (by decide)) (by rw [← program_size]; exact limit)
  have active : Active s (some l.number) a := by
    refine ⟨h.valid, stored, limit, h.width, (fr.reg _ (by decide)).trans h.column, ?_, h.frames.same fr.mem, ?_⟩
    · simp [a, get_put, mode]
    · rintro n ⟨⟩
      exact ⟨(h.recordAt split).1, by simp [a, get_put, num]⟩
  execute_pc L.enterRecord .. L.enterRecord_4
  exact restartLine active split ((fr.reg _ (by decide)).trans pos) (by omega)

theorem beginLine (h : Active s loc m) (split : s.work.lines = pre ++ ls)
    (pos : m.get .X10 = .ofNat 64 (start pre)) (enough : 13787 ≤ gas) :
    Sim (Spec.beginLine .terminal s ls) (exec gas pc%L.beginLine m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 8
  obtain ⟨limit, fits, _⟩ := h.suffix split
  let a := compared m .X10 (m.get .X11)
  have active := h.cmp .X10 (m.get .X11)
  rw [more (step%L.beginLine _), BitVec.shiftLeft_zero, more (step%L.beginLine_4 _), compared_ge]
  cases ls with
  | nil =>
    rw [ite_eq_left (by simp [limit, pos, records])]
    exact prompt active (by omega)
  | cons l post =>
    have len : (records (l :: post)).length = (record l).length + (records post).length :=
      List.length_append
    rw [Store.record_length] at len
    rw [ite_eq_right (by
      rw [decide_eq_true_eq, limit, pos, Store.ofNat_ge (by omega) (by omega)]
      omega)]
    obtain ⟨small, _, _, _, line⟩ := h.recordAt split
    rw [record, List.append_assoc, bytesAt.append] at line
    have read : ∃ b, exec (k+6) pc%L.beginLine_8 a = exec k pc%L.enterRecord b ∧ Frame a b [.X27, .X20, .X5] ∧
        b.get .X5 = .ofNat 64 l.number := by
      have buf : bytesAt a (start pre) [l.number.toUInt8, (l.number >>> 8).toUInt8] := line.1
      obtain ⟨lo, hi⟩ := bytesAt.cons.mp buf
      have high := (bytesAt.cons.mp hi).1
      have idx : a.get .X10 = .ofNat 64 (start pre) := pos
      have next : BitVec.ofNat 64 (start pre) + 1 = .ofNat 64 (start pre + 1) := by
        rw [BitVec.ofNat_add (start pre) 1]; rfl
      execute_pc L.beginLine_8 .. L.beginLine_28
      refine ⟨_, rfl, ?_, ?_⟩
      · refine Frame.put ?_ (by decide)
        refine Frame.put ?_ (by decide)
        refine Frame.put ?_ (by decide)
        refine Frame.put ?_ (by decide)
        refine Frame.put ?_ (by decide)
        exact Frame.refl.put (by decide)
      · simp only [get_put, read_put, idx, ite_true, show XReg.X20 ≠ .X5 by decide,
          show XReg.X27 ≠ .X5 by decide, show XReg.X27 ≠ .X10 by decide,
          show XReg.X5 ≠ .X10 by decide, show XReg.X27 ≠ .X20 by decide,
          ite_false, small_mask (show start pre < 65536 by omega), lo, next,
          small_mask (show start pre + 1 < 65536 by omega), high, Store.header (by omega : l.number ≤ 65535)]
    obtain ⟨b, run, fr, value⟩ := read
    rw [run]
    exact enterRecord (active.keep fr) split ((fr.reg _ (by decide)).trans pos) value (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
