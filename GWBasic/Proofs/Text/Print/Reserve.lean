import GWBasic.Proofs.Text.Print.Margin

/-! Reserve the display cells for a complete item before emitting its bytes. The column and optional CR LF agree with Text.row. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}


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

end GWBasic.Proofs.Text.Print
