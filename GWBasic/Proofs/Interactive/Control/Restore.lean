import GWBasic.Proofs.Interactive.Control.FrameRead
import GWBasic.Proofs.Interactive.Control.Advance

namespace GWBasic.Proofs.Interactive.Entry.Flow.Stack

open GWBasic.Core GWBasic.AArch64

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop budget : Nat} {i : Nat}
  {loc : Option Nat}

theorem originBounds {d} (act : Active s loc m d)
    {row : Nat} (origin : Origin s.work.lines stop p.line p.following row) :
    row < 65536 ∧ p.line.getD 0 < 65536 ∧ (row = 0 ↔ p.line = none) ∧
    (∀ n, p.line = some n → n ≤ 65529) := by
  cases p with
  | mk line body following =>
    dsimp only at origin ⊢
    cases origin with
    | direct _ => simp
    | @stored pre l post split _ =>
      obtain ⟨le,_,_,bound,_⟩ := act.recordAt split
      have low : 1024 ≤ Store.start pre := Nat.le_add_right _ _
      simp; omega

private theorem resumed {d} (act : Active s loc m d) {row : Nat}
    (origin : Origin s.work.lines stop p.line p.following row)
    (fr : Frame m t readFrameRegs)
    (record : t.get .X10 = .ofNat 64 row)
    (line : t.get .X12 = .ofNat 64 (p.line.getD 0)) (kind : t.get .X24 = mode p.line) :
    Active s p.line t d ∧ Place s.work t stop p.line p.following := by
  have limit := (fr.reg .X11 (by decide)).trans act.limit
  have work := transfer act.stored fr.mem (fr.reg _ (by decide)) (by rw [← program_size]; exact limit)
  refine ⟨⟨act.valid,work,limit,act.width,(fr.reg _ (by decide)).trans act.column,kind,
    act.frames.same fr.mem,?_⟩,?_⟩
  · intro l eq
    exact ⟨(originBounds (p := p) act origin).2.2.2 l eq,by simpa [eq] using line⟩
  cases p with
  | mk line body following =>
    dsimp only at origin ⊢
    cases origin with
    | direct high => exact .direct high
    | stored split last => exact .stored split record last

/-- Returning to a saved direct or stored statement restores its origin,
then reads the delimiter and uses the ordinary statement continuation. -/
theorem restore {d} (act : Active s loc m d) (saved : Saved s.work.lines p m i)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+7 < 65536)
    (pc : Int64) (lo : budget+29 ≤ gas) :
    ∃ g t endPos ys, budget ≤ g ∧
      exec gas pc%L.restoreFrame (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Active s p.line t d ∧ Place s.work t endPos p.line p.following ∧
      Cursor endPos ys t ∧ Boundary ys p.body ∧ Reach p.body ∧ t.get .X8 = .ofNat 64 i := by
  obtain ⟨stop,xs,row,buf,edge,src,origin,mem⟩ := saved
  obtain ⟨sr,sl,zero,_⟩ := originBounds (p := p) act origin
  let a := m.put .X30 pc.toUInt64.toBitVec
  have call : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨j,rfl⟩ := splitGas gas 21
  obtain ⟨u,first,fu,pos,recAddr,num⟩ := readFrame ((call.reg _ (by decide)).trans ptr)
    fit buf.fits sr sl (mem.same call.mem) j
  obtain ⟨k,rfl⟩ := splitGas j 5
  obtain ⟨g,b,left,second,fb,kind⟩ := restoreMode recAddr sr zero k
  obtain ⟨l,rfl⟩ := splitGas g 3
  have frame := fu.trans (fb.weaken (by decide))
  obtain ⟨t,third,ft,cur⟩ := readToken (buf.keep (frame.mem.trans call.mem))
    ((fb.reg _ (by decide)).trans pos) l
  rw [frame.ret,show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl]] at third
  have all := frame.trans (ft.weaken (by decide))
  obtain ⟨h,place⟩ := resumed (p := p) (act.keep call) origin all
    ((ft.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans recAddr))
    ((ft.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans num)) ((ft.reg _ (by decide)).trans kind)
  exact ⟨l,t,stop,xs,by omega,first.trans (second.trans third),h,place,cur,edge,src,
    (all.reg _ (by decide)).trans ((call.reg _ (by decide)).trans ptr)⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Stack
