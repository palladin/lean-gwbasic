import GWBasic.Proofs.Text.Operand
import GWBasic.Proofs.Text.Control.Origin

/-! Lift an internal instruction to a live execution while exposing
preservation of the string temporaries to its caller. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (Frame located)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m : MachineState} {pc dst : Int64}
  {rs : List XReg}

theorem Active.advance {sp} (h : Active w env shadow loc lines pc s m sp) (fr : Frame s t rs)
    (action : Block.atInstruction pc s = .ok (.internal,located dst t)) (gas : Nat)
    (plain : pc ≠ pollPC := by decide +kernel)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    ∃ b, Active w env shadow loc lines dst t b sp ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,step,rep,kept⟩ := Block.single h.here.rep plain action
  exact ⟨b,h.keep fr (h.toLive.move fr rep kept curr last) mode number base column,kept,
    Statement.internal_cycle step gas⟩

theorem Active.assigned {sp} {r : XReg} {v : Word} (h : Active w env shadow loc lines pc s m sp)
    (action : Machine.cpu code.labels ⟨m.data,pc⟩ (opcode pc) = .ok ⟨CPU.assign m.data r v,dst⟩)
    (gas : Nat) (ok : ordinary r := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (endPC : addressOK codeSize dst := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun)
    (scratch : r ∉ [XReg.X9,.X11,.X24,.X12,.X10,.X13] := by decide) :
    ∃ b, Active w env shadow loc lines dst (s.put r v) b sp ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨rep,kept,step⟩ := Block.assigned h.here.rep action gas ok bound endPC plain
  have fr : Frame s (s.put r v) [r] := Frame.refl.put (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at scratch
  refine ⟨_,h.keep fr (h.toLive.move fr rep kept ?_ ?_) ?_ ?_ ?_ ?_,kept,step⟩ <;>
    simp only [List.mem_singleton] <;> grind

end GWBasic.Proofs.Text.Control
