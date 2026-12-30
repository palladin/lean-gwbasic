import GWBasic.Proofs.Text.Loop.Retain

/-! Reserve the new frame and save the resume cursor. The matching NEXT will supply the remaining address. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Kept origin updateOrigin siteBounds)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow.Stack.Extended (pushSize saveCursor)
open Statement (Rest)
variable {v : Value} {j : Nat} {bs : List UInt8}


theorem push (h : Active w env shadow loc lines textpc%L.saveStride_56 s m)
    (src : SourceAt w shadow r s loc lines stop) (rest : Rest r xs ys)
    (cur : Cursor stop (packed xs) s) (data : Data hdr s (base env.stack.length) i kind)
    (ptr : s.get .X8 = .ofNat 64 (base env.stack.length))
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (space : env.stack.length < Spec.frameLimit)
    (pending : Spec.Pending) (enough : 6400035 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending)
      ⟨loc,ys,lines⟩ hdr Spec.Session.invalidCounter)) (Console.cycle .terminal gas (.running none m)) := by
  let j := base env.stack.length
  have fit : j+24 ≤ 496 := room space
  obtain ⟨row,site,record⟩ := siteOf src
  obtain ⟨sr,sl,zero,_⟩ := siteBounds (env:=env) h.toLive site
  obtain ⟨mode,num⟩ := origin h.origin
  let a := s.put .X30 (textpc%L.saveStride_60).toUInt64.toBitVec
  have fa : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,step,sz⟩ := pushSize ((fa.reg _ (by decide)).trans ptr) space 0
  have reg (r : XReg) (free : r ∉ [XReg.X0,.X27,.X30]) : b.get r = s.get r :=
    (sz.reg r (fun e => free (List.mem_append_left [XReg.X30] e))).trans
      (fa.reg r (by simp at free;simp [free]))
  have small : stop - (packed xs).length < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) cur.fits
  obtain ⟨k,rfl⟩ := splitGas gas 32
  obtain ⟨g,t,left,saved,wr,kept⟩ := saveCursor (p:=⟨loc,ys,lines⟩) ((reg _ (by decide)).trans ptr)
    (by change j+7 < _;omega) ((reg _ (by decide)).trans cur.ptr) small
    ((reg _ (by decide)).trans mode) (record.imp_left ((reg _ (by decide)).trans ·))
    (fun l eq => (reg _ (by decide)).trans (num l eq)) sr sl zero.mpr k
  rw [sz.ret,show CPU.returnPC a .X30 = textpc%L.saveStride_60 by
    unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl];rfl] at saved
  obtain ⟨ma,ra,ka,eqa⟩ := Block.silent h.here.rep (more (textstep%L.saveStride_56 s) (gas:=0)) (k+31)
  obtain ⟨mb,rb,kb,eqb⟩ := Block.silent ra step (k+27)
  obtain ⟨mt,rt,kt,_,eqt⟩ := Block.reaches rb
    (saved.trans (Block.exit (by decide +kernel : Entry.Flow.Stack.Extended.region.cut textpc%L.saveStride_60 = true) _ _))
  have fits := h.frames.fits
  have len : (savedBytes (positionOf stop xs) row (loc.getD 0)).length = 6 := rfl
  change Writes b t (j+2) (savedBytes (positionOf stop xs) row (loc.getD 0)) _ at wr
  have mem : Kept env.stack.length s t :=
    ((Kept.same fa.mem).trans (Kept.write sz fits (.inr ⟨rfl,rfl⟩))).trans
      (Kept.write wr fits (.inl ⟨Nat.le_add_right _ _,by omega⟩))
  have live := mem.live (env:=env) h.toLive ((wr.reg _ (by decide)).trans (reg _ (by decide)))
    ((wr.reg _ (by decide)).trans (reg _ (by decide))) rt ((ka.trans kb).trans kt)
  have st : Frames.Represents w shadow env.stack t 1 :=
    ⟨fits,wr.preserve (by omega) (sz.bytes (by simp)) (by simp) (.inr (by omega)),h.frames.cells.keep mem.frames⟩
  have regs (ne : loc ≠ none) : t.get .X10 = s.get .X10 ∧ t.get .X12 = s.get .X12 :=
    ⟨(kept ne).1.trans (reg _ (by decide)),(kept ne).2.trans (reg _ (by decide))⟩
  have found : Searching w env shadow loc lines textpc%L.saveStride_60 t mt :=
    ⟨live,updateOrigin h.origin ((wr.reg _ (by decide)).trans (reg _ (by decide))) regs,
      (wr.reg _ (by decide)).trans ((reg _ (by decide)).trans h.column),st⟩
  have info : Data hdr t j i kind := by
    apply data.transfer
    intro start bs buf safe
    exact wr.preserve (by omega)
      (sz.preserve (by simp) (buf.same fa.mem) (by omega) (by simp;omega)) (by omega) (by omega)
  have header : HeaderAt w shadow env ⟨loc,ys,lines⟩ hdr t i kind :=
    ⟨space,(wr.reg _ (by decide)).trans ((reg _ (by decide)).trans ptr),
      (wr.reg _ (by decide)).trans ((reg _ (by decide)).trans dest),info,
      r,xs,stop,row,((Loop.row r.origin).ok.sub r.suffix.subset),rest,Frames.Keep.site mem.frames site,
      wr.bytes (by omega)⟩
  rw [eqa,eqb,eqt]
  exact searchStart header found (preserveSource mem src found.origin (fun ne => (regs ne).1))
    rest (preserveCursor mem h src rest.suffix cur ((wr.reg _ (by decide)).trans (reg _ (by decide)))
      ((wr.reg _ (by decide)).trans (reg _ (by decide)))) pending (by omega)

end GWBasic.Proofs.Text.Loop
