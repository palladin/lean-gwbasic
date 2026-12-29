import GWBasic.Proofs.Interactive.Control.FrameWrite
import GWBasic.Proofs.Interactive.Control.Begin

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Value)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {stop : Nat} {xs : Code} {d : Nat}
  {fs : List Spec.Frame} {u : CPU.State} {bs : List UInt8} {a : Nat} {rs : List XReg}

/-- A push or pop preserves every cell strictly below the changed
frame, the scalar banks, and the token buffers. -/
def Retains (d : Nat) (m t : CPU.State) : Prop :=
  ∀ {i bytes}, bytesAt m i bytes →
    (256 ≤ i ∧ i + bytes.length ≤ base d ∨
     512 ≤ i ∧ i + bytes.length ≤ 877 ∨
     1024 ≤ i ∧ i + bytes.length ≤ 63240) → bytesAt t i bytes

theorem Retains.trans (a : Retains d m t) (b : Retains d t u) : Retains d m u :=
  fun buf pos => b (a buf pos) pos

theorem Retains.same (mem : t.mem = m.mem) : Retains d m t := fun buf _ => buf.same mem

theorem Retains.write (w : Writes m t a bs rs) (fits : d ≤ Spec.frameLimit)
    (room : base d ≤ a ∧ a+bs.length ≤ 496 ∨ a = 877 ∧ bs.length = 1) : Retains d m t := by
  intro i bytes buf window
  unfold base at window
  unfold Spec.frameLimit at fits
  unfold base at room
  exact w.preserve (by omega) buf (by omega) (by omega)

theorem Retains.cells {ls fs} (h : Retains d m t) (c : Cells ls m fs)
    (len : fs.length = d := by rfl) : Cells ls t fs := by
  subst d
  exact c.keep (fun buf pos => h buf (by omega))

theorem Retains.buffer (h : Retains d m t) (buf : Buffer stop xs m) : Buffer stop xs t := by
  exact buf.preserve fun bytes lo hi => h bytes (.inr (.inr ⟨lo,hi⟩))

theorem Retains.work {w : Spec.Workspace} (h : Retains d m t) (mem : Stored w m)
    (index : t.get .X9 = m.get .X9) (limit : t.get .X11 = m.get .X11) : Stored w t := by
  refine ⟨mem.capacity,index.trans mem.current,by rw [limit]; exact mem.limit,
    h mem.listing (.inr (.inr ?_)), h mem.idle (.inr (.inl (by decide))),mem.typed,?_⟩
  · have := mem.capacity; rw [program_size]; omega
  · intro j k
    apply h (mem.values j k)
    right; left
    have typed := mem.typed j k
    cases val : scalar w j k <;> rw [val] at typed <;> cases typed <;>
      simp [slot,valueBytes,littleEndian,Value.kind] <;> omega

theorem Retains.status {a b} (h : Retains d m t) (ctx : Status s p stop m a)
    (st : Represents s.work.lines fs t b)
    (get : ∀ r ∈ [XReg.X9,.X11,.X13,.X24], t.get r = m.get r)
    (kept : p.line ≠ none → t.get .X10 = m.get .X10 ∧ t.get .X12 = m.get .X12) :
    Status {s with stack := fs} p stop t b := by
  have act := ctx.active
  refine ⟨⟨act.valid,h.work act.stored (get _ (by decide)) (get _ (by decide)),
    (get _ (by decide)).trans act.limit,act.width,(get _ (by decide)).trans act.column,
    (get _ (by decide)).trans act.direct,st,?_⟩,?_,ctx.source⟩
  · intro l eq
    exact ⟨(act.location l eq).1,(kept (by simp [eq])).2.trans (act.location l eq).2⟩
  · cases p with
    | mk loc body rest =>
      obtain ⟨_,place,_⟩ := ctx
      dsimp only at kept place ⊢
      cases place with
      | direct high => exact .direct high
      | stored cut ptr last => exact .stored cut ((kept (by simp)).1.trans ptr) last

theorem originInfo {d} (h : Status s p stop m d) :
    ∃ row, Origin s.work.lines stop p.line p.following row ∧
      (m.get .X10 = .ofNat 64 row ∨ p.line = none ∧ row = 0) ∧
      row < 65536 ∧ p.line.getD 0 < 65536 ∧ (p.line = none → row = 0) := by
  cases p with
  | mk loc body rest =>
    obtain ⟨act,place,_⟩ := h
    dsimp only at act place ⊢
    cases place with
    | direct high => exact ⟨0,.direct high,.inr ⟨rfl,rfl⟩,by decide,by decide,fun _ => rfl⟩
    | @stored pre l post cut ptr last =>
      obtain ⟨num,_,_,len,_⟩ := act.recordAt cut
      exact ⟨_,.stored cut last,.inl ptr,by omega,by simpa using (by omega : l.number < 65536),by simp⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
