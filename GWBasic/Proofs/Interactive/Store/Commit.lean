import GWBasic.Proofs.Interactive.Store.WriteRecord

/-! Commit only after the capacity test. The suffix is already safe
when the new record is written. We return to the editor without Ok. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Line)

variable {s : CPU.State} {i gas n : Nat} {pre post ls : List Line} {l : Line}

both_images

def updated (pre post : List Line) (l : Line) := pre ++ addition l ++ post
abbrev start (ls : List Line) := 1024 + (records ls).length

theorem packed_update (pre post : List Line) (l : Line) :
    records (updated pre post l) = records pre ++ added l ++ records post := by
  simp only [records, updated, added, List.flatMap_append]

theorem update_length (pre post : List Line) (l : Line) :
    (records (updated pre post l)).length =
      (records pre).length + (added l).length + (records post).length := by
  rw [packed_update, List.length_append, List.length_append]

/-- At the shift branch X2 and X15 delimit the same suffix in
the original and the proposed layout. -/
structure Layout (pre post : List Line) (l : Line) (i : Nat) (s : CPU.State) : Prop where
  idle : bytesAt s 876 [0]
  old : i + (records post).length ≤ 61324
  fits : (records (updated pre post l)).length ≤ 60300
  number : s.get .X7 = .ofNat 64 l.number
  direct : s.get .X24 = 0
  column : s.get .X13 = 0
  dest : s.get .X10 = .ofNat 64 (start pre)
  len : s.get .X6 = .ofNat 64 (added l).length
  src : s.get .X2 = .ofNat 64 i
  dst : s.get .X15 = .ofNat 64 (start pre + (added l).length)
  limit : s.get .X11 = .ofNat 64 (i + (records post).length)
  endPtr : s.get .X8 = .ofNat 64 (start (updated pre post l))
  front : bytesAt s 1024 (records pre)
  tail : bytesAt s i (records post)
  size : (body l).length ≤ 2295
  buf : bytesAt s 61440 (body l ++ [0])
  finish : s.get .X3 = .ofNat 64 (61440 + (body l).length)

/-- A successful record shift preserves the idle input flag and
leaves the new listing ready for the variable reset. -/
structure Written (ls : List Line) (n : Nat) (s : CPU.State) : Prop where
  fits : (records ls).length ≤ 60300
  current : s.get .X9 = .ofNat 64 n
  number : s.get .X7 = .ofNat 64 n
  limit : s.get .X11 = .ofNat 64 (start ls)
  listing : bytesAt s 1024 (records ls)
  idle : bytesAt s 876 [0]
  direct : s.get .X24 = 0
  column : s.get .X13 = 0

theorem write (h : Layout pre post l i s) (small : l.number ≤ 65529)
    (budget : 21000 + 8*(records post).length ≤ gas) :
    ∃ g t, 1900 ≤ g ∧ Written (updated pre post l) l.number t ∧
      exec gas pc%L.resize_24 s = exec g pc%L.edited t := by
  have bound := h.fits
  rw [update_length] at bound
  have stop : start (updated pre post l) = start pre + (added l).length + (records post).length := by
    simp only [start, update_length, Nat.add_assoc]
  have hi : start pre + (added l).length + (records post).length ≤ 61324 := by
    unfold start; omega
  obtain ⟨g, a, lo, shift, mv⟩ := move gas 20285 (by omega) h.old hi h.src h.dst h.limit
    (by rw [← stop]; exact h.endPtr) h.tail
  have before' := mv.preserve h.front (by unfold start at hi; omega) (.inl (Nat.le_add_right _ _))
  have staged := mv.preserve h.buf (by have := h.size; rw [List.length_append, List.length_singleton]; omega) (.inr (by omega))
  obtain ⟨k, u, spare, store, wr, cur, last⟩ := writeRecord g 1900 (by omega) small h.size
    (by omega : start pre + (added l).length ≤ 61324)
    ((mv.reg _ (by decide)).trans h.number) ((mv.reg _ (by decide)).trans h.dest)
    ((mv.reg _ (by decide)).trans h.finish) ((mv.reg _ (by decide)).trans h.len) staged
  have room : start pre + (added l).length ≤ 65536 := by omega
  have listing : bytesAt u 1024 (records (updated pre post l)) := by
    rw [packed_update, List.append_assoc, bytesAt.append, bytesAt.append]
    refine ⟨wr.preserve room before' (by unfold start at room; omega) (.inl (Nat.le_refl _)),
      wr.bytes room, wr.preserve room mv.bytes (by omega) (.inr (Nat.le_refl _))⟩
  have lo : 877 ≤ start pre := by unfold start; omega
  have early := mv.preserve h.idle (by decide) (.inl (by simp; omega))
  have idle := wr.preserve room early (by decide) (.inl (by simp; omega))
  exact ⟨k, u, spare, ⟨h.fits,
    cur.trans ((mv.reg _ (by decide)).trans h.number),
    (wr.reg _ (by decide)).trans ((mv.reg _ (by decide)).trans h.number),
    last.trans ((mv.reg _ (by decide)).trans h.endPtr), listing, idle,
    (wr.reg _ (by decide)).trans ((mv.reg _ (by decide)).trans h.direct),
    (wr.reg _ (by decide)).trans ((mv.reg _ (by decide)).trans h.column)⟩, shift.trans store⟩

end_images

verify_pc L.edited .. L.edited_4

theorem erased (fits : (records ls).length ≤ 60300) (current : s.get .X9 = .ofNat 64 n)
    (limit : s.get .X11 = .ofNat 64 (start ls)) (listing : bytesAt s 1024 (records ls))
    (idle : bytesAt s 876 [0]) (gas : Nat) :
    ∃ t, exec (gas+1823) pc%L.clearVariables s = exec gas (CPU.returnPC s .X30) t ∧
      Stored {lines := ls, current := n} t ∧ Writes s t 512 zeros clearRegs := by
  obtain ⟨t, run, wr⟩ := clearVariables gas s
  have room : 512 + zeros.length ≤ 1024 := by rw [zeros, List.length_replicate]; decide
  refine ⟨t, run, fresh fits ((wr.reg _ (by decide)).trans current)
    ((wr.reg _ (by decide)).trans limit)
    (wr.preserve (by omega) listing (by omega) (.inr room))
    (wr.preserve (by omega) idle (by decide) (.inr (by rw [zeros, List.length_replicate]; decide))) (wr.bytes (by omega)), wr⟩

private theorem done (enough : 1827 ≤ gas) (fits : (records ls).length ≤ 60300)
    (current : s.get .X9 = .ofNat 64 n) (_num : s.get .X7 = .ofNat 64 n)
    (limit : s.get .X11 = .ofNat 64 (start ls)) (listing : bytesAt s 1024 (records ls))
    (idle : bytesAt s 876 [0]) (_mode : s.get .X24 = 0) (_col : s.get .X13 = 0) :
    ∃ t, Stored {lines := ls, current := n} t ∧ exec gas pc%L.edited s = .pure (.next (Model.accept [] t)) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1827
  let a := s.put .X30 pc%L.edited_4
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨u, clear, work, keep⟩ := erased (s := a) fits ((fr.reg _ (by decide)).trans current)
    ((fr.reg _ (by decide)).trans limit) (listing.same fr.mem) (idle.same fr.mem) (k+3)
  have link : CPU.returnPC a .X30 = pc%L.edited_4 := by
    unfold CPU.returnPC a
    rw [get_put, ite_eq_left rfl]; rfl
  rw [link] at clear
  have ptr : u.get .X11 = .ofNat 64 (1024 + Spec.used ls) := by
    rw [← program_size]
    exact (keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans limit)
  obtain ⟨t, saved, back⟩ := acceptStored work ptr k
  exact ⟨t, saved, (more (step%L.edited _)).trans (clear.trans ((more (step%L.edited_4 u)).trans back))⟩

theorem acceptWritten (h : Written ls n s) (enough : 1900 ≤ gas) :
    ∃ t, Stored {lines := ls, current := n} t ∧
      exec gas pc%L.edited s = .pure (.next (Model.accept [] t)) :=
  done (by omega) h.fits h.current h.number h.limit h.listing h.idle h.direct h.column

end GWBasic.Proofs.Interactive.Entry.Store
