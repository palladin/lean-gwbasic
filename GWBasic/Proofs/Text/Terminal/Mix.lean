import GWBasic.Proofs.Text.Terminal.Digits

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put encoded)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Datum)
open Statement (Fragment)
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Spec.Text (colorCode)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i a last : Nat} {b : UInt8} {xs : Code} {r : Fragment} {bs : List UInt8} {v : Datum}
  {base : Nat}

/-! The assembly reverses the outer two bits of a BASIC color index when selecting the ANSI color. -/

verify_text L.colorCommand .. L.colorCommand_20
verify_text L.colorCommand_64 .. L.colorCommand_64
verify_text L.foreground .. L.background_12
verify_text L.background_32 .. L.palette_20
verify_text L.palette_28 .. L.palette_28

theorem steady : Message textpc%L.colorCommand_24 textpc%L.colorCommand_64 (encoded "\x1b[25;") := by
  emit_text_bytes
theorem blinking : Message textpc%L.blinking textpc%L.foreground (encoded "\x1b[5;") := by
  emit_text_bytes
theorem startBG : Message textpc%L.background_16 textpc%L.background_32 (encoded "\x1b[") := by
  emit_text_bytes
theorem paletteEnd : Message textpc%L.palette_32 textpc%L.palette_40 (encoded "m") := by
  emit_text_bytes

def colorBase (n : Nat) := if n % 16 < 8 then 30 else 90

def bits (x : Word) := ((x &&& 1) <<< 2) + (x &&& 2) + ((x &&& 4) >>> 2)

private theorem values : ∀ i : Fin 32,
    bits (.ofNat 64 i.val) = .ofNat 64 (colorCode i.val) ∧ colorCode i.val ≤ 7 ∧
    ((BitVec.ofNat 64 i.val &&& 8) == 0) = decide (i.val % 16 < 8) := by
  decide +kernel

theorem paletteValue (small : i < 32) :
    bits (.ofNat 64 i) = .ofNat 64 (colorCode i) ∧ colorCode i ≤ 7 ∧
    ((BitVec.ofNat 64 i &&& 8) == 0) = decide (i % 16 < 8) := values ⟨i,small⟩

theorem addBlue (d : MachineData) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.palette_24⟩ (opcode textpc%L.palette_24) =
      .ok ⟨CPU.assign d .X16 (CPU.val d .X16 + (CPU.val d .X0 >>> 2)),textpc%L.palette_28⟩ := by
  change @Except.ok String MachineState ⟨CPU.assign d .X16
    ((CPU.val d .X16).take 64 + ((CPU.val d .X0).take 64 >>> 2)),textpc%L.palette_28⟩ = _
  simp [BitVec.take]

theorem paletteReturn (h : Ending w env shadow r loc lines last xs textpc%L.palette_40 s m)
    (link : CPU.returnPC s .X8 = dst) (gas : Nat) (ok : addressOK codeSize dst) :
    ∃ b, Ending w env shadow r loc lines last xs dst s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.active.here.rep
  have data : CPU.DataRep s m.data := rep.state.data.pc s.pc
  have step : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.palette_40⟩ (opcode textpc%L.palette_40) =
      .ok ⟨m.data,dst⟩ := by
    change @Except.ok String MachineState ⟨m.data, Int64.ofInt ((CPU.val m.data .X8).take 64).signed⟩ = _
    rw [data.values,←link]
    simp [BitVec.take, BitVec.signed, CPU.returnPC]
    rfl
  have after := Zero.represents rep data rfl ok
  have fr : Frame s s [] := .refl
  exact ⟨_,h.move fr (h.active.keep fr (h.active.toLive.move fr after (.refl _))),
    Zero.internal gas rep step⟩

/-! Build the color parameter in X16. X8 saves the caller's link across the decimal printer. -/

abbrev paintRegs := XReg.X8 :: unsignedRegs

private theorem assemble (s : CPU.State) :
    ∃ t, Frame s t paintRegs ∧ CPU.returnPC t .X8 = CPU.returnPC s .X30 ∧
      t.get .X16 + (t.get .X0 >>> 2) = s.get .X16 + bits (s.get .X3) ∧
      exec 6 textpc%L.palette s = exec 0 textpc%L.palette_24 t := by
  let a := s.put .X8 (s.get .X30)
  let b := a.put .X0 (a.get .X3 &&& 1)
  let c := b.put .X16 (b.get .X16 + (b.get .X0 <<< 2))
  let d := c.put .X0 (c.get .X3 &&& 2)
  let e := d.put .X16 (d.get .X16 + (d.get .X0 <<< 0))
  let t := e.put .X0 (e.get .X3 &&& 4)
  refine ⟨t,by unfold t e d c b a;keep_registers,?_,?_,?_⟩
  · simp [CPU.returnPC,t,e,d,c,b,a,get_put]
  · simp [t,e,d,c,b,a,get_put,bits,BitVec.add_assoc]
  · rw [more (textstep%L.palette _),more (textstep%L.palette_4 _),more (textstep%L.palette_8 _),
      more (textstep%L.palette_12 _),more (textstep%L.palette_16 _),more (textstep%L.palette_20 _)]

theorem mix (h : Ending w env shadow r loc lines last xs textpc%L.palette s m)
    (small : i < 32) (index : s.get .X3 = .ofNat 64 i) (start : s.get .X16 = .ofNat 64 base)
    (gas : Nat) :
    ∃ t u, Frame s t paintRegs ∧ Ending w env shadow r loc lines last xs textpc%L.palette_28 t u ∧
      CPU.returnPC t .X8 = CPU.returnPC s .X30 ∧ t.get .X16 = .ofNat 64 (base + colorCode i) ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨v,f,link,val,path⟩ := assemble s
  rw [index,start,(paletteValue small).1,BitVec.ofNat_add_ofNat] at val
  obtain ⟨b,rep,kept,_,same⟩ := Block.append (region:=region) (g:=6)
    (dst:=located textpc%L.palette_24 v) (bs:=[]) h.active.here.rep path (gas+1)
  rw [show ∀ x : Cycle State, output [] x = x from fun _ => rfl] at same
  have active := h.active.keep f (h.active.toLive.move f rep kept)
  have data : CPU.DataRep v b.data := rep.state.data.pc v.pc
  have add := addBlue b.data
  rw [data.values,val] at add
  obtain ⟨u,last,_,step⟩ := active.assigned add gas
  have result : Frame s (v.put .X16 (.ofNat 64 (base + colorCode i))) paintRegs := f.put (by decide)
  refine ⟨_,u,result,h.move result last,?_,by rw [get_put,ite_eq_left rfl],same.trans step⟩
  rw [CPU.returnPC,get_put,ite_eq_right (by decide)]
  exact link

end GWBasic.Proofs.Text.Terminal
