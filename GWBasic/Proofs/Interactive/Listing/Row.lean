import GWBasic.Proofs.Interactive.Listing.Command

/-! The two exits from the line writer. LIST ends the row with CR/LF
and tests the next header, EDIT returns the captured text to the
keyboard. The body of the writer is shared. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

variable {w : Workspace} {pre post : List Line} {l : Line} {t : CPU.State}

theorem currentValid (h : Store.Valid w) (small : n ≤ 65529) :
    Store.Valid {w with current := n} :=
  ⟨h.toListing, h.size, h.order, small, h.plain⟩

theorem currentStored (h : Stored w m) (val : t.get .X9 = .ofNat 64 n)
    (lim : t.get .X11 = .ofNat 64 (start w.lines)) (mem : t.mem = m.mem) :
    Stored {w with current := n} t := by
  refine ⟨h.capacity, val, .inr ?_, ?_, h.idle.same mem, h.typed, ?_⟩
  · rw [← program_size]; exact lim
  · exact h.listing.same mem
  · exact fun i k => (h.values i k).same mem

theorem Active.current (h : Active s loc m) (small : n ≤ 65529)
    (r : XReg) (value : m.get r = .ofNat 64 n) :
    Active {s with work.current := n} loc (m.put .X9 (m.get r)) := by
  have fr : Frame m (m.put .X9 (m.get r)) [.X9] := Frame.refl.put (by decide)
  have lim := (fr.reg .X11 (by decide)).trans h.limit
  exact ⟨currentValid h.valid small,
    currentStored h.stored (by simp [get_put, value]) lim rfl, lim,
    h.width, (fr.reg _ (by decide)).trans h.column, (fr.reg _ (by decide)).trans h.direct,
    h.frames.same fr.mem, fun k eq => ⟨(h.location k eq).1, (fr.reg _ (by decide)).trans (h.location k eq).2⟩⟩

abbrev rowSaved : List XReg := [.X8, .X11, .X12, .X13, .X24]

def Render : Prop := ∀ {w m pre l post gas}, Store.Valid w → Stored w m →
  w.lines = pre ++ l :: post → m.get .X10 = .ofNat 64 (start pre) →
  m.get .X5 = .ofNat 64 l.number → m.get .X11 = .ofNat 64 (start w.lines) →
  490000 ≤ gas →
  ∃ g t, 80 ≤ g ∧ segment gas pc%L.writeLine m = Trace.emit (encoded l.text) (segment g pc%L.listEol t) ∧
    Stored {w with current := l.number} t ∧ (∀ r ∈ rowSaved, t.get r = m.get r) ∧
    t.get .X4 = .ofNat 64 (start pre + (record l).length) ∧
    LineOK ((encoded l.text).take capacity) ∧
    ∀ {fs}, Stack.Represents w.lines fs m → Stack.Represents w.lines fs t

verify_pc L.listEol .. L.listEol_48

private theorem nextNumber {i : Nat} {s : CPU.State} (gas : Nat) (small : i + 1 < 65536) (bound : n ≤ 65535)
    (pos : s.get .X10 = .ofNat 64 i) (buf : bytesAt s i (littleEndian n 2)) :
    ∃ a : CPU.State, exec (gas+6) pc%L.listEol_24 s = exec gas pc%L.listEol_48 a ∧
      Frame s a [.X27, .X20, .X5] ∧ a.get .X5 = .ofNat 64 n := by
  change bytesAt s i [n.toUInt8, (n >>> 8).toUInt8] at buf
  obtain ⟨lo, hi⟩ := bytesAt.cons.mp buf
  have high := (bytesAt.cons.mp hi).1
  have next : BitVec.ofNat 64 i + 1 = .ofNat 64 (i+1) := by rw [BitVec.ofNat_add]; rfl
  execute_pc L.listEol_24 .. L.listEol_44
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  · simp only [get_put, read_put, pos, ite_true, show XReg.X20 ≠ .X5 by decide,
      show XReg.X27 ≠ .X5 by decide, show XReg.X27 ≠ .X10 by decide,
      show XReg.X5 ≠ .X10 by decide, show XReg.X27 ≠ .X20 by decide,
      ite_false, small_mask (show i < 65536 by omega), lo, next, small_mask small, high, Store.header bound]

private theorem following (h : Active s loc m) (split : s.work.lines = pre ++ post)
    (pos : m.get .X4 = .ofNat 64 (start pre)) (hi : last ≤ 65529)
    (top : m.get .X8 = .ofNat 64 last) (enough : 44 ≤ gas) :
    Sim (Spec.listLines .terminal s loc (post.takeWhile (·.number ≤ last))) (exec gas pc%L.listEol_12 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 3
  let a := m.put .X10 (m.get .X4)
  have fr : Frame m a [.X10] := Frame.refl.put (by decide)
  have idx : a.get .X10 = .ofNat 64 (start pre) := by simp [a, get_put, pos]
  have active := h.keep fr
  obtain ⟨limit, fit, _⟩ := active.suffix split
  have bound : (a.get .X11 ≤ a.get .X10) ↔ (records post).length = 0 := by
    rw [limit, idx, Store.ofNat_ge (by omega) (by omega)]; omega
  let b := compared a .X10 (a.get .X11)
  have act := active.cmp .X10 (a.get .X11)
  have step : exec (k+3) pc%L.listEol_12 m = exec k (if (records post).length = 0 then pc%L.ok else pc%L.listEol_24) b := by
    refine (more (step%L.listEol_12 _)).trans ?_
    change exec (k+2) pc%L.listEol_16 a = _
    rw [more (step%L.listEol_16 _), BitVec.shiftLeft_zero, more (step%L.listEol_20 _), compared_ge]
    simp only [decide_eq_true_eq, bound]; rfl
  rw [step]
  cases post with
  | nil =>
    rw [ite_eq_left (show (records []).length = 0 from rfl)]
    exact prompt act (by omega)
  | cons l post =>
    have ne : (records (l :: post)).length ≠ 0 := by
      rw [show records (l :: post) = record l ++ records post from rfl, List.length_append, Store.record_length]
      omega
    obtain ⟨small, _, _, fits, buf⟩ := act.recordAt split
    rw [Store.record_length] at fits
    rw [record, List.append_assoc, bytesAt.append] at buf
    obtain ⟨u, rfl⟩ := splitGas k 6
    obtain ⟨t, read, keep, num⟩ := nextNumber (s := b) u (by omega) (by omega : l.number ≤ 65535) idx buf.1
    obtain ⟨v, rfl⟩ := splitGas u 1
    rw [ite_eq_right ne, read, more (step%L.listEol_48 _)]
    exact listNext (act.keep keep) split ((keep.reg _ (by decide)).trans idx) num hi
      ((keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans top)) (by omega)

private theorem endRow (h : Active s loc m) (split : s.work.lines = pre ++ post)
    (pos : m.get .X4 = .ofNat 64 (start pre)) (hi : last ≤ 65529)
    (top : m.get .X8 = .ofNat 64 last) (enough : 80 ≤ gas) :
    Sim (Spec.emit "\r\n" (Spec.listLines .terminal {s with column := 0} loc
      (post.takeWhile (·.number ≤ last)))) (exec gas pc%L.listEol m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 12
  let a := (compared m .X24 3).put .X30 pc%L.listEol_12
  have act := (h.cmp .X24 3).link pc%L.listEol_12
  have ne : ¬(mode loc == 3) = true := by cases loc <;> simp [mode] <;> decide
  obtain ⟨t, run, fr, val⟩ := Display.newline a k
  have ret : CPU.returnPC a .X30 = pc%L.listEol_12 := by simp [a, CPU.returnPC, get_put]; rfl
  have init : Frame m a [.X30] := Frame.refl.cmp.put (by decide)
  rw [more (step%L.listEol _), more (step%L.listEol_4 _), compared_eq, h.direct, ite_eq_right ne,
    more (step%L.listEol_8 _), run, ret]
  exact Match.output _ (following (act.col fr (column := 0) (by decide) val) split
    ((fr.reg _ (by decide)).trans ((init.reg _ (by decide)).trans pos)) hi
    ((fr.reg _ (by decide)).trans ((init.reg _ (by decide)).trans top)) (by omega))

theorem writeRow (render : Render) : WriteRow := by
  intro s loc lines m row pending
  obtain ⟨pre, l, post, last, split, _, hi, rfl, idx, num, top⟩ := row.interval
  have h := row.active
  obtain ⟨g, t, left, run, mem, saved, pos, _, frames⟩ :=
    render h.valid h.stored split idx num h.limit (by decide : 490000 ≤ slice)
  have active : Active {s with work.current := l.number} loc t := by
    refine ⟨currentValid h.valid (h.recordAt split).1, mem, (saved _ (by decide)).trans h.limit,
      h.width, (saved _ (by decide)).trans h.column, (saved _ (by decide)).trans h.direct,
      frames h.frames, ?_⟩
    exact fun k eq => ⟨(h.location k eq).1, (saved _ (by decide)).trans (h.location k eq).2⟩
  have addr : start pre + (record l).length = start (pre ++ [l]) := by
    simp [start, records, Nat.add_assoc]
  rw [addr] at pos
  have rest := endRow active (pre := pre ++ [l]) (post := post) (by simp [split]) pos hi
    ((saved _ (by decide)).trans top) left
  rw [Spec.step, pending, ← segment_none, run, Trace.normal, segment_none]
  change Sim (output (encoded (l.text ++ "\r\n")) _) _
  rw [encoded_append, output_append]
  exact Match.output _ rest

theorem editRow (render : Render) (valid : Store.Valid w) (stored : Stored w m)
    (split : w.lines = pre ++ l :: post)
    (idx : m.get .X10 = .ofNat 64 (start pre)) (num : m.get .X5 = .ofNat 64 l.number)
    (lim : m.get .X11 = .ofNat 64 (start w.lines)) (flag : m.get .X24 = 3)
    (enough : 490000 ≤ gas) :
    Sim (Spec.prefill w l) (segment gas pc%L.writeLine m (some #[])) := by
  obtain ⟨g, t, left, run, mem, saved, _, ok, _⟩ := render valid stored split idx num lim enough
  obtain ⟨k, rfl⟩ := splitGas g 4
  have small := valid.number l (by rw [split]; simp)
  have tag := (saved .X24 (by decide)).trans flag
  rw [run, Trace.start, internal (step%L.listEol _), internal (step%L.listEol_4 _), compared_eq, tag,
    ite_eq_left (by decide), accept, Option.getD_some, List.toList_toArray]
  let a := located pc%L.accept_4 ((compared t .X24 3).put .X30 pc%L.accept_4)
  have fr : Frame t a [.X30] := by
    have link : Frame t ((compared t .X24 3).put .X30 pc%L.accept_4) [.X30] := Frame.refl.cmp.put (by decide)
    exact ⟨rfl, link.reg⟩
  have kept := transfer (t := a) mem fr.mem (fr.reg _ (by decide)) (by
    rw [fr.reg _ (by decide), saved _ (by decide), lim, ← program_size])
  have matched : Sim (Spec.accept {w with current := l.number} ((encoded l.text).take capacity))
      (.pure (.next (Model.accept ((encoded l.text).take capacity) a))) :=
    by
      rw [Model.accept, List.take_take, Nat.min_self]
      exact .next (.input ⟨currentValid valid small, kept⟩ ok)
  exact Match.output _ matched

end GWBasic.Proofs.Interactive.Entry.Flow
