import GWBasic.Proofs.Text.Terminal.Palette

/-! Build the color parameter in X16. X8 saves the caller's link across the decimal printer. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)
open Spec.Text (colorCode)
variable {fg bg : Option Nat} {base : Nat}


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
