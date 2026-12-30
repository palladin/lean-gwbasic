import GWBasic.Proofs.Text.Expression.Call
import GWBasic.Proofs.Text.Control.Step

/-! A string result names a 256-byte temporary. The stringPointer
subroutine checks its tag and computes the physical address. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

namespace Pointer

open Interactive.Entry (compared compared_eq get_compared)
open ImageIndex (opcode)

verify_text L.stringPointer .. L.stringPointer_4
verify_text L.stringPointer_12 .. L.stringPointer_16

theorem base (h : d.regs.X26 = 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.stringPointer_8⟩ (opcode textpc%L.stringPointer_8) =
      .ok ⟨CPU.assign d .X0 73728,textpc%L.stringPointer_12⟩ := by
  change @Except.ok String MachineState
    ⟨CPU.assign d .X0 (d.regs.X26.toBitVec.take 64 + 8192),textpc%L.stringPointer_12⟩ = _
  rw [h]
  rfl

theorem check {sp} (h : Active w env shadow loc lines textpc%L.stringPointer s m sp) (gas : Nat) :
    ∃ t b, Frame s t [] ∧
      Active w env shadow loc lines
        (if s.get .X15 == 1 then textpc%L.stringPointer_8 else textpc%L.typeMismatch) t b sp ∧
      CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  let t := compared s .X15 1
  have fr : Frame s t [] := Frame.refl.cmp
  obtain ⟨b,h',first,one⟩ := h.advance fr (textstep%L.stringPointer s) (gas+1)
  have cond : Block.atInstruction textpc%L.stringPointer_4 t = .ok (.internal,located
      (if s.get .X15 == 1 then textpc%L.stringPointer_8 else textpc%L.typeMismatch) t) := by
    rw [textstep%L.stringPointer_4]
    change Except.ok (Event.internal, located (if (!(s.get .X15 == 1)) then textpc%L.typeMismatch else
      textpc%L.stringPointer_8) t) = _
    cases s.get .X15 == 1 <;> rfl
  obtain ⟨c,last,second,two⟩ := h'.advance (Frame.refl (rs := [])) cond gas
  exact ⟨t,c,fr,last,first.trans second,one.trans two⟩

abbrev regs : List XReg := [.X0,.X17]

theorem compute {sp} (h : Active w env shadow loc lines textpc%L.stringPointer_8 s m sp)
    (link : CPU.returnPC s .X30 = dst) (gas : Nat) :
    ∃ t b, Frame s t regs ∧ Active w env shadow loc lines dst t b sp ∧
      t.get .X17 = address (s.get .X17) ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,start,one,fst⟩ := h.assigned (base h.here.base) (gas+2)
  let a := s.put .X0 73728
  let t := a.put .X17 (a.get .X0 + (a.get .X17 <<< 8))
  have fa : Frame s a regs := Frame.refl.put (by decide)
  have ft : Frame a t regs := Frame.refl.put (by decide)
  obtain ⟨c,ret,two,snd⟩ := start.advance ft (textstep%L.stringPointer_12 a) (gas+1)
  have fr := fa.trans ft
  have lr : CPU.returnPC t .X30 = dst := by
    rw [←link,CPU.returnPC,CPU.returnPC,fr.reg _ (by decide)]
  obtain ⟨v,last,three,third⟩ := ret.advance (Frame.refl (rs := [])) (textstep%L.stringPointer_16 t) gas
  rw [lr] at last
  refine ⟨t,v,fr,last,?_,one.trans (two.trans three),fst.trans (snd.trans third)⟩
  simp [t,a,address,get_put]

end Pointer

end GWBasic.Proofs.Text.Expression
