import GWBasic.Proofs.Text.Frames.Available
import GWBasic.Proofs.Text.Control.Step

/-! Publish a return cursor in the new physical slot and retain every older frame. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Interactive.Entry.Flow.Stack.Extended
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}

theorem origin (h : Origin w shadow s loc lines) :
    s.get .X24 = mode loc ∧ ∀ l, loc = some l → s.get .X12 = .ofNat 64 l := by
  cases h with
  | direct d => exact ⟨d,fun _ e => nomatch e⟩
  | stored _ _ d n => exact ⟨d,fun _ e => by cases e;exact n⟩

theorem updateOrigin (h : Origin w shadow s loc lines)
    (d : t.get .X24 = s.get .X24)
    (keep : loc ≠ none → t.get .X10 = s.get .X10 ∧ t.get .X12 = s.get .X12) :
    Origin w shadow t loc lines := by
  cases h with
  | direct eq => exact .direct (d.trans eq)
  | stored pos b eq n =>
    obtain ⟨x,y⟩ := keep (by simp)
    exact .stored pos (x.trans b) (d.trans eq) (y.trans n)

theorem pushSub (h : Active w env shadow loc lines textpc%L.saveSub_4 s m)
    (ok : CodeOK r.encoded.body) (src : SourceAt w shadow r s loc lines stop)
    (cur : Cursor stop (packed xs) s) (rest : Rest r xs ys)
    (ptr : s.get .X8 = .ofNat 64 (base env.stack.length)) (room : env.stack.length < Spec.frameLimit)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Active w {env with stack:=.sub ⟨loc,ys,lines⟩::env.stack} shadow loc lines
      textpc%L.seekLine t u ∧ t.get .X17 = s.get .X17 ∧
      Console.cycle .terminal (gas+36) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let i := base env.stack.length
  have fit : i + 24 ≤ 496 := by unfold i base;unfold Spec.frameLimit at room;omega
  obtain ⟨row,site,record⟩ := siteOf src
  obtain ⟨sr,sl,zero,_⟩ := siteBounds (env:=env) h.toLive site
  obtain ⟨modeEq,num⟩ := origin h.origin
  obtain ⟨a,step,first,ret⟩ := subTag ptr (by change i < _;omega)
  obtain ⟨b,moreSize,size⟩ := pushSize ((first.reg _ (by decide)).trans ptr) room 0
  have reg (r : XReg) (free : r ∉ [XReg.X0,.X27,.X30]) : b.get r = s.get r :=
    (size.reg r (fun e => free (List.mem_append_left [XReg.X30] e))).trans (first.reg r free)
  have small : stop - (packed xs).length < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) cur.fits
  obtain ⟨j,t,left,saved,wr,kept⟩ := saveCursor (p:=⟨loc,ys,lines⟩) ((reg _ (by decide)).trans ptr)
    (by change i + 7 < _;omega) ((reg _ (by decide)).trans cur.ptr) small
    ((reg _ (by decide)).trans modeEq) (record.imp_left ((reg _ (by decide)).trans ·))
    (fun l eq => (reg _ (by decide)).trans (num l eq)) sr sl zero.mpr (gas+1)
  rw [size.ret,ret] at saved
  obtain ⟨ma,ra,ka,eqa⟩ := Block.silent h.here.rep step (gas+32)
  obtain ⟨mb,rb,kb,eqb⟩ := Block.silent ra moreSize (gas+28)
  obtain ⟨g,rfl⟩ := splitGas j 1
  obtain ⟨mt,rt,kt,_,eqt⟩ := Block.reaches rb
    (saved.trans (Block.exit (by decide +kernel : region.cut textpc%L.saveSub_20 = true) _ _))
  have fits := h.frames.fits
  have len : i+2 + (savedBytes (positionOf stop xs) row (loc.getD 0)).length ≤ 496 := by
    change i+2+6 ≤ 496;omega
  change Writes b t (i+2) (savedBytes (positionOf stop xs) row (loc.getD 0)) _ at wr
  have mem : Kept env.stack.length s t :=
    ((Kept.write first fits (.inl ⟨Nat.le_refl _,by change i+1 ≤ 496;omega⟩)).trans
      (Kept.write size fits (.inr ⟨rfl,rfl⟩))).trans (Kept.write wr fits (.inl ⟨Nat.le_add_right _ _,len⟩))
  have top : bytesAt t i [0] := by
    apply wr.preserve (by omega)
    · apply size.preserve (by simp)
      · exact first.bytes (by change i+1 ≤ 65536;omega)
      · change i+1 ≤ 65536;omega
      · left;change i+1 ≤ 877;omega
    · change i+1 ≤ 65536;omega
    · left;change i+1 ≤ i+2;omega
  have st : Frames.Represents w shadow (.sub ⟨loc,ys,lines⟩::env.stack) t := by
    refine ⟨room,?_,.cons (.sub top ⟨r,xs,stop,row,ok,rest,Frames.Keep.site mem.frames site,wr.bytes (by omega)⟩)
      (h.frames.cells.keep mem.frames)⟩
    exact wr.preserve (by omega) (size.bytes (by simp)) (by simp) (.inr (by omega))
  have live := mem.live (env:=env) h.toLive ((wr.reg _ (by decide)).trans (reg _ (by decide)))
    ((wr.reg _ (by decide)).trans (reg _ (by decide))) rt ((ka.trans kb).trans kt)
  have active : Active w {env with stack:=.sub ⟨loc,ys,lines⟩::env.stack} shadow loc lines
      textpc%L.saveSub_20 t mt := by
    refine ⟨live,updateOrigin h.origin ((wr.reg _ (by decide)).trans (reg _ (by decide))) ?_,
      (wr.reg _ (by decide)).trans ((reg _ (by decide)).trans h.column),st⟩
    intro ne
    exact ⟨(kept ne).1.trans (reg _ (by decide)),(kept ne).2.trans (reg _ (by decide))⟩
  obtain ⟨u,last,_,run⟩ := active.advance (Frame.refl (rs:=[])) (textstep%L.saveSub_20 _) g
  exact ⟨g,t,u,by omega,last,(wr.reg _ (by decide)).trans (reg _ (by decide)),
    eqa.trans (eqb.trans (eqt.trans run))⟩

end GWBasic.Proofs.Text.Control.Stack
