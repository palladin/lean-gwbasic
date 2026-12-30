import GWBasic.Proofs.Text.Print.Reserve
import GWBasic.Proofs.Text.Evaluation.Focus

/-! A PRINT expression returning a string leaves a slot number in X17. Resolve the slot, then load its one-byte length without consuming the temporary. -/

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
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}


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

end GWBasic.Proofs.Text.Print
