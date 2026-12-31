import GWBasic.Proofs.Text.Loop.Retain
import GWBasic.Proofs.Text.LineInput.Save
import GWBasic.Proofs.Interactive.Loop.Fields

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry (Frame get_put located splitGas Writes)
open Entry.Flow (packed size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count savedBytes)
open Statement (Cursor Fragment Rest)
open Control.Reference (keep)
open Control.Path (exec more)
open Spec (Code Value NumericType Counter Header)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
open Entry.Flow.Loop (Data At room span)
open Control.Stack (siteOf Kept origin updateOrigin siteBounds)
open Entry.Flow.Stack.Extended (pushSize saveCursor)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {c : Counter} {P : Invariant}
  {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending} {v : Value}
  {j : Nat} {bs : List UInt8}

/-! Reserve the new frame and save the resume cursor. The matching NEXT will supply the remaining address. -/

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

/-! Each header value is written in packed form. Only the reserved slot or the temporary start-value field may change. -/

section
open Entry.Flow.Loop (storeRegs)
open Entry.Packed (Holds)
open Entry.Scan.Extended (region)

theorem written (h : Active w env shadow loc lines pc s m)
    (wr : Writes s t j bs rs) (area : base env.stack.length ≤ j ∧ j+bs.length ≤ 496 ∨ 880 ≤ j ∧ j+bs.length ≤ 912)
    (rep : Block.Represents (located dst t) u) (k : CPU.PreservesUpper m.data u.data)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (recAddr : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    Active w env shadow loc lines dst t u := by
  refine ⟨?_,h.origin.keep (wr.reg _ mode) (wr.reg _ number) (wr.reg _ recAddr),
    (wr.reg _ column).trans h.column,?_⟩
  · rcases area with slot | temp
    · exact (Kept.write wr h.frames.fits (.inl slot)).live (env:=env) h.toLive
        (wr.reg _ curr) (wr.reg _ last) rep k
    exact (LineInput.scratch wr temp.1 temp.2).live (env:=env) h.toLive
      (wr.reg _ curr) (wr.reg _ last) rep k
  rcases area with slot | temp
  · exact ⟨h.frames.fits,wr.preserve (by omega) h.frames.size (by simp) (.inr (by omega)),
      h.frames.cells.keep (Kept.write wr h.frames.fits (.inl slot)).frames⟩
  exact h.frames.preserve (fun buf range => wr.preserve (by omega) buf (by omega) (by omega))

theorem writeAt {call : Int64} {addr : Word} (h : Active w env shadow loc lines pc s m)
    (val : Holds s v) (pos : addr = .ofNat 64 j)
    (area : base env.stack.length ≤ j ∧ j+Entry.Packed.bytes v.kind ≤ 496 ∨
      880 ≤ j ∧ j+Entry.Packed.bytes v.kind ≤ 912)
    (move : Block.atInstruction pc s = .ok (.internal,located call (s.put .X19 addr)))
    (bl : Block.atInstruction call (s.put .X19 addr) = .ok (.internal,located textpc%L.writePacked
      ((s.put .X19 addr).put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (first : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : call ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : region.cut dst = true := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Writes s t j (valueBytes (storageValue v)) storeRegs ∧
      Active w env shadow loc lines dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+82) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := (s.put .X19 addr).put .X30 dst.toUInt64.toBitVec
  have link : Frame s a [.X19,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have whereAt : a.get .X19 = .ofNat 64 j := by simp [a,get_put,pos]
  obtain ⟨b,one,hb,kb⟩ := Block.single h.here.rep first move
  obtain ⟨c,two,hc,kc⟩ := Block.single hb second bl
  obtain ⟨g,t,left,wr,_,run⟩ := Entry.Scan.Extended.Packed.writeValue (val.frame link) whereAt (by omega) gas
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at run
  have write := (wr.weaken (by decide : Entry.Packed.clobbered ⊆ storeRegs)).before (link.weaken (by decide))
  obtain ⟨u,rep,kept,_,eq⟩ := Block.reaches (region:=region) hc (run.trans (Block.exit cut g t))
  exact ⟨g,t,u,left,write,written h write (by rw [span];exact area) rep (kb.trans (kc.trans kept)),
    kb.trans (kc.trans kept),(Statement.internal_cycle one _).trans ((Statement.internal_cycle two _).trans eq)⟩

end

/-! The frame's tag, width and direction are set before storing the stride. -/

open Entry.Flow.Loop (narrowBytes)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds)
open Entry.Flow.Loop renaming Block → Fields

variable {start bound stride : Value}

theorem fields (h : Active w env shadow loc lines textpc%L.saveStride_4 s m)
    (ptr : s.get .X8 = .ofNat 64 (base env.stack.length)) (space : env.stack.length < Spec.frameLimit)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s stride) (typed : stride.kind = kind)
    (gas : Nat) :
    ∃ t u, Fields s t (base env.stack.length) i kind stride ∧
      Kept env.stack.length s t ∧ Active w env shadow loc lines textpc%L.saveStride_48 t u ∧
      Console.cycle .terminal (gas+11) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have fit := room space
  obtain ⟨b,a,t,path,wb,wa,wt⟩ := Entry.Flow.Loop.Extended.fields ptr fit dest val typed 0
  obtain ⟨u,rep,upper,eq⟩ := Block.silent h.here.rep path gas
  have f : Fields s t (base env.stack.length) i kind stride := ⟨b,a,wb,wa,wt⟩
  have mem := ((Kept.write wb h.frames.fits (.inl ⟨Nat.le_refl _,by simp;omega⟩)).trans
    (Kept.write wa h.frames.fits (.inl ⟨by omega,by simp;omega⟩))).trans
    (Kept.write wt h.frames.fits (.inl ⟨by omega,by simp;omega⟩))
  have keep : bytesAt t 877 [count env.stack.length] := by
    apply wt.preserve (by simp;omega) _ (by simp) (.inr (by simp;omega))
    apply wa.preserve (by simp;omega) _ (by simp) (.inr (by simp;omega))
    exact wb.preserve (by simp;omega) h.frames.size (by simp) (.inr (by simp;omega))
  exact ⟨t,u,f,mem,⟨mem.live (env:=env) h.toLive (f.reg _ (by decide)) (f.reg _ (by decide)) rep upper,
    h.origin.keep (f.reg _ (by decide)) (f.reg _ (by decide)) (f.reg _ (by decide)),
    (f.reg _ (by decide)).trans h.column,h.frames.fits,keep,h.frames.cells.keep mem.frames⟩,eq⟩

open Entry.Flow.Loop.Extended hiding Cursor exec more in
theorem saveFields (h : Active w env shadow loc lines textpc%L.saveStride_4 s m)
    (src : SourceAt w shadow r s loc lines stop) (rest : Rest r xs ys)
    (cur : Cursor stop (packed xs) s) (narrow : kind ≠ .double)
    (first : At s 880 start) (lim : At s (base env.stack.length+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : stride.kind = kind)
    (ptr : s.get .X8 = .ofNat 64 (base env.stack.length))
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s stride)
    (space : env.stack.length < Spec.frameLimit)
    (pending : Spec.Pending) (enough : 6400128 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending)
      ⟨loc,ys,lines⟩ ⟨name i kind,start,bound,stride⟩ Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  have fit := room space
  obtain ⟨j,rfl⟩ := splitGas gas 11
  obtain ⟨a,b,block,mem,atA,eq⟩ := fields h ptr space dest val z j
  have site := preserveSource mem src atA.origin (fun _ => block.reg _ (by decide))
  have look := preserveCursor mem h src rest.suffix cur (block.reg _ (by decide)) (block.reg _ (by decide))
  have short := narrowBytes narrow
  have pos : a.get .X8+16 = .ofNat 64 (base env.stack.length+16) := by
    rw [block.reg _ (by decide),ptr,BitVec.ofNat_add];rfl
  obtain ⟨k,rfl⟩ := splitGas j 82
  obtain ⟨g,t,u,low,wr,last,_,run⟩ := writeAt atA (block.held val) pos
    (.inl ⟨by omega,by rw [z];omega⟩) (dst:=textpc%L.saveStride_56)
    (textstep%L.saveStride_48 _) (textstep%L.saveStride_52 _) k
  obtain ⟨next,ct⟩ := lowWrite (env:=env) atA.toLive site rest.suffix look wr (by rw [span,z];omega)
  rw [eq,run]
  exact push last next rest ct (block.data fit wr narrow first lim x y z)
    ((wr.reg _ (by decide)).trans ((block.reg _ (by decide)).trans ptr))
    ((wr.reg _ (by decide)).trans ((block.reg _ (by decide)).trans dest)) space pending (by omega)

open Entry.Flow.Loop.Extended hiding Cursor exec more in
theorem saveStride (h : Active w env shadow loc lines textpc%L.saveStride s m)
    (src : SourceAt w shadow r s loc lines stop) (rest : Rest r xs ys)
    (cur : Cursor stop (packed xs) s) (narrow : kind ≠ .double)
    (first : At s 880 start) (lim : At s (base env.stack.length+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : stride.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s stride)
    (space : env.stack.length < Spec.frameLimit)
    (pending : Spec.Pending) (enough : 6400136 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending)
      ⟨loc,ys,lines⟩ ⟨name i kind,start,bound,stride⟩ Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨g,t,u,left,fr,last,ptr,_,eq⟩ := Control.Stack.available h
    (dst:=textpc%L.saveStride_4) (textstep%L.saveStride _) j
  rw [ite_eq_right (Nat.not_le.mpr space)] at last
  rw [eq]
  exact saveFields last (src.keep fr) rest (keep cur fr) narrow (first.same fr.mem) (lim.same fr.mem)
    x y z (ptr space) ((fr.reg _ (by decide)).trans dest) (val.frame fr) space pending (by omega)

end GWBasic.Proofs.Text.Loop
