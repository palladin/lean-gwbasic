import GWBasic.Proofs.Text.Print.Margin
import GWBasic.Proofs.Text.Evaluation.Focus

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put located splitGas)
open Kraken.AArch64 (MachineState MachineData XReg)
open Expression.Temps (At)
open High (HasByte)
open Terminal (Width)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64} {b : UInt8}
  {d : MachineData} {p : Word} {cs : List Char} {c : Char} {x : String} {cols col len : Nat}
  {loc : Option Nat} {k : Action.Done Unit}

/-! Reserve the display cells for a complete item before emitting its bytes. The column and optional CR LF agree with Text.row. -/

private theorem nonempty (h : At n textpc%L.reserveItem_8 s m)
    (cfg : Width m.data cols) (pos : s.get .X13 = .ofNat 64 col) (count : s.get .X6 = .ofNat 64 len)
    (bound : col ≤ 80) (small : len ≤ 512) (nz : 0 < len) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t rowRegs ∧ At n (CPU.returnPC s .X28) t u ∧
      t.get .X13 = .ofNat 64 (afterRow cols col len) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+24) (.running none m) = output (beforeRow cols col len)
        (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨j,a,b,left,rep,fr,width,kb,eb⟩ := Terminal.widthCall h.rep h.area.base cfg
    (dst:=textpc%L.reserveItem_12) (textstep%L.reserveItem_8 _) (gas+19)
  have length := (fr.reg .X6 (by decide)).trans count
  obtain ⟨k,t,le,ft,atStart,path⟩ := checkMargin width ((fr.reg _ (by decide)).trans pos)
    length (Width.range cfg) bound small nz
  obtain ⟨l,rfl⟩ := splitGas j k
  obtain ⟨c,hc,kc,ec⟩ := emitted rep path l
  have ready : At n textpc%L.addWidth t c := ⟨hc,h.area.upper (kb.trans kc)⟩
  have saved : CPU.returnPC t .X28 = CPU.returnPC s .X28 := by
    rw [CPU.returnPC,ft.reg _ (by decide),fr.reg _ (by decide)];rfl
  obtain ⟨i,rfl⟩ := splitGas l 6
  have marginBound : margin cols col len ≤ 80 := by unfold margin;split <;> omega
  obtain ⟨g,v,u,low,fv,last,atEnd,ku,eu⟩ :=
    addWidth ready ((ft.reg _ (by decide)).trans width) atStart ((ft.reg _ (by decide)).trans length)
      (Width.range cfg) marginBound small nz i
  rw [saved] at last
  refine ⟨g,v,u,by omega,(fr.weaken (by decide)).trans ((ft.weaken (by decide)).trans fv),last,
    by rw [afterRow,ite_eq_right (Nat.ne_of_gt nz)];exact atEnd,kb.trans (kc.trans ku),?_⟩
  rw [show gas+24 = gas+19+5 by omega,eb,ec,eu]

theorem reserveItem (h : At n textpc%L.reserveItem s m)
    (cfg : Width m.data cols) (pos : s.get .X13 = .ofNat 64 col) (count : s.get .X6 = .ofNat 64 len)
    (bound : col ≤ 80) (small : len ≤ 512) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t rowRegs ∧ At n (CPU.returnPC s .X30) t u ∧
      t.get .X13 = .ofNat 64 (afterRow cols col len) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+26) (.running none m) = output (beforeRow cols col len)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X28 (s.get .X30)
  have fr : Frame s a rowRegs := Frame.refl.put (by decide)
  have length := (fr.reg .X6 (by decide)).trans count
  have column : a.get .X13 = .ofNat 64 col := by simp [a,get_put,pos]
  have saved : CPU.returnPC a .X28 = CPU.returnPC s .X30 := by simp [CPU.returnPC,a,get_put]
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.reserveItem _) (gas+25)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.reserveItem_4 a) (gas+24)
  have test : (a.get .X6 == 0) = true ↔ len = 0 := by
    rw [length,beq_iff_eq];exact Entry.Store.ofNat_eq (y:=0) (by omega) (by decide)
  by_cases zero : len = 0
  · rw [ite_eq_left (test.mpr zero)] at hc
    obtain ⟨u,last,ku,eu⟩ := hc.step (textstep%L.itemReady _) (gas+23)
    rw [saved] at last
    refine ⟨gas+23,a,u,by omega,fr,last,by simpa [afterRow,zero] using column,kb.trans (kc.trans ku),?_⟩
    rw [eb,ec,eu,beforeRow,ite_eq_left zero]
    exact (show ∀ x : Cycle State, x = output [] x from fun _ => rfl) _
  rw [ite_eq_right (mt test.mp zero)] at hc
  obtain ⟨g,t,u,low,ft,last,atEnd,ku,eu⟩ :=
    nonempty hc (cfg.keep (kb.trans kc)) column length bound small (by omega) gas
  rw [saved] at last
  exact ⟨g,t,u,low,fr.trans ft,last,atEnd,kb.trans (kc.trans ku),eb.trans (ec.trans eu)⟩

theorem beginItem (h : At n pc s m)
    (cfg : Width m.data cols) (pos : s.get .X13 = .ofNat 64 col) (count : s.get .X6 = .ofNat 64 len)
    (bound : col ≤ 80) (small : len ≤ 512)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.beginItem (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Frame s t rowRegs ∧ At n dst t u ∧
      t.get .X13 = .ofNat 64 (afterRow cols col len) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+28) (.running none m) = output (beforeRow cols col len)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a rowRegs := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,eb⟩ := h.step bl (gas+27) plain
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.beginItem _) (gas+26)
  obtain ⟨g,t,u,low,ft,last,atEnd,ku,eu⟩ :=
    reserveItem hc (cfg.keep (kb.trans kc)) (col:=col) (len:=len)
      (by simp [get_put,pos]) (by simp [get_put,count]) bound small gas
  have saved : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  rw [saved] at last
  exact ⟨g,t,u,low,fr.trans ft,last,atEnd,kb.trans (kc.trans ku),eb.trans (ec.trans eu)⟩

/-! A PRINT expression returning a string leaves a slot number in X17. Resolve the slot, then load its one-byte length without consuming the temporary. -/

section
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code)
open Statement (Fragment)

variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line} {stop : Nat}
  {xs : Code} {r : Fragment}

verify_text L.printText .. L.printText
verify_text L.printText_8 .. L.printText_24

theorem stringLength {reg : XReg}
    (h : Focus w env shadow r loc lines stop n xs pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.stringPointer
      (s.put .X30 dst.toUInt64.toBitVec))) (tag : s.get .X15 = 1)
    (slot : StringAt m.data (s.get .X17) x) (gas : Nat)
    (ins : ImageIndex.opcode dst = ⟨.W32,.LDRB reg (Block.atReg .X17)⟩ := by rfl)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (ok : ordinary reg := by decide)
    (bound : index dst < ImageIndex.codeSize := by decide +kernel)
    (endPC : addressOK ImageIndex.codeSize (dst+4) := by decide +kernel)
    (keep : reg ≠ .X17 := by decide) :
    ∃ t u, Frame s t (reg :: Expression.Pointer.changes) ∧ At n (dst+4) t u ∧
      t.get .X17 = address (s.get .X17) ∧ t.get reg = .ofNat 64 x.length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,b,link,lr,start,kb,eb⟩ := Expression.Pointer.call h.active bl (gas+4) plain
  rw [tag,ite_eq_left (by decide)] at start
  obtain ⟨t,c,ft,last,ptr,kc,ec⟩ := Expression.Pointer.compute start lr (gas+1)
  rw [link.reg _ (by decide)] at ptr
  have high := kb.trans kc
  have here : At n dst t c := ⟨last.here.rep,h.machine.area.upper high⟩
  have read : HasByte c.data (CPU.val c.data .X17) x.length.toUInt8 := by
    have data : CPU.DataRep t c.data := here.rep.state.data.pc t.pc
    rw [data.values,ptr]
    exact (slot.keep high).length
  obtain ⟨u,after,ku,eu⟩ := here.assign (r:=reg) (v:=CPU.widen x.length.toUInt8) (dst:=dst+4)
    (by rw [ins];exact Block.byteLoad reg .X17 read) gas
    ok bound endPC (by rw [ins];exact nofun)
  have frame : Frame s t Expression.Pointer.changes :=
    (link.weaken (by decide)).trans (ft.weaken (by decide))
  refine ⟨_,u,(frame.weaken (by simp)).put (by simp),after,?_,?_,high.trans ku,eb.trans (ec.trans eu)⟩
  · rw [get_put,ite_eq_right keep,ptr]
  rw [get_put,ite_eq_left rfl,Entry.Packed.widen_nat]
  exact congrArg (BitVec.ofNat 64) (Nat.mod_eq_of_lt slot.short)

theorem displayCall (h : At n pc s m)
    (buf : Buffer m.data (s.get .X17) cs) (len : s.get .X6 = .ofNat 64 cs.length)
    (short : cs.length < 256)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.displayBytes
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(32*cs.length+4)) (.running none m) = output (rendered cs)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have f : Frame s a byteRegs := Frame.refl.put (by decide)
  obtain ⟨b,hb,kb,eb⟩ := h.step bl (gas+(32*cs.length+3)) plain
  have input : Buffer b.data (a.get .X17) cs := by
    rw [show a.get .X17 = s.get .X17 by simp [a,get_put]]
    exact buf.keep (h.rep.state.data.pc s.pc) (hb.rep.state.data.pc a.pc) f.mem kb
  obtain ⟨g,t,u,low,fr,last,k,eq⟩ := displayBytes hb input (by simp [get_put,len]) short gas
  have ret : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  rw [ret] at last
  exact ⟨g,t,u,low,f.trans fr,last,kb.trans k,eb.trans eq⟩

end

/-! A zero-length string skips the display loop. Other strings skip the length byte and write precisely the reserved item. -/

open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code)
open Statement (Fragment)

variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line} {stop : Nat}
  {xs : Code} {r : Fragment}

private theorem stringBody (h : At n textpc%L.printText_12 s m)
    (slot : StringAt m.data p x) (ptr : s.get .X17 = address p) (len : s.get .X6 = .ofNat 64 x.length)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n textpc%L.itemEnd t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8168) (.running none m) = output (rendered x.toList)
        (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.printText_12 _) (gas+8167)
  have short : x.toList.length < 256 := by rw [String.length_toList];exact slot.short
  have count : s.get .X6 = .ofNat 64 x.toList.length := by rw [String.length_toList];exact len
  rw [count] at hb
  by_cases empty : x.toList = []
  · rw [ite_eq_left ((testLength short).mpr empty)] at hb
    refine ⟨gas+8167,s,b,by omega,.refl,hb,kb,?_⟩
    rw [eb,empty,show rendered [] = [] by decide +kernel]
    exact (show ∀ z : Cycle State, z = output [] z from fun _ => rfl) _
  rw [ite_eq_right (mt (testLength short).mp empty)] at hb
  let a := s.put .X17 (s.get .X17+1)
  have fr : Frame s a byteRegs := Frame.refl.put (by decide)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.printText_16 _) (gas+8166)
  have buf : Buffer c.data (a.get .X17) x.toList := by
    rw [show a.get .X17 = address p+1 by simp [a,get_put,ptr]]
    exact buffer (slot.keep (kb.trans kc))
  obtain ⟨j,fit⟩ := splitGas (gas+8166) (32*x.toList.length+4)
  obtain ⟨g,t,d,low,ft,last,kd,ed⟩ := displayCall hc buf (by simp [get_put,count])
    short (dst:=textpc%L.printText_24) (textstep%L.printText_20 _) j
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨u,after,ku,eu⟩ := last.step (textstep%L.printText_24 _) k
  refine ⟨k,t,u,by omega,fr.trans ft,after,kb.trans (kc.trans (kd.trans ku)),?_⟩
  rw [eb,ec,fit,ed,eu]

abbrev itemRegs : List XReg := [.X0,.X6,.X13,.X17,.X20,.X22,.X28,.X30]

def moved (env : Runtime) (cols len : Nat) (range : cols = 40 ∨ cols = 80) :=
  env.move (afterRow cols env.column len) (bounded range env.bound)

theorem printText (h : Focus w env shadow r loc lines stop n xs textpc%L.printText s m)
    (tag : s.get .X15 = 1) (slot : StringAt m.data (s.get .X17) x) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w
      (moved env env.width x.length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.itemEnd t u ∧
      Console.cycle .terminal (gas+8203) (.running none m) = output (beforeRow env.width env.column x.length)
        (output (rendered x.toList) (Console.cycle .terminal g (.running none u))) := by
  obtain ⟨a,b,fr,ha,ptr,len,kb,eb⟩ := stringLength h (reg:=.X6) (dst:=textpc%L.printText_4)
    (textstep%L.printText _) tag slot (gas+8196)
  have cfg := Terminal.widthOf h.active.saved.persistent
  obtain ⟨j,c,d,le,fc,hc,atCol,kd,ed⟩ := beginItem ha (cfg.keep kb)
    ((fr.reg _ (by decide)).trans h.active.column) len env.bound (by have := slot.short;omega)
    (dst:=textpc%L.printText_12) (textstep%L.printText_8 _) (gas+8168)
  obtain ⟨i,rfl⟩ := splitGas j 8168
  obtain ⟨g,t,u,low,ft,last,ku,eu⟩ := stringBody hc (slot.keep (kb.trans kd))
    ((fc.reg _ (by decide)).trans ptr) ((fc.reg _ (by decide)).trans len) i
  have all : Frame s t itemRegs := (fr.weaken (by decide)).trans
    ((fc.weaken (by decide)).trans (ft.weaken (by decide)))
  have final := h.update all last (kb.trans (kd.trans ku)) _ (bounded (Width.range cfg) env.bound)
    ((ft.reg _ (by decide)).trans atCol)
  exact ⟨g,t,u,by omega,final,by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print
