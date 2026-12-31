import GWBasic.Proofs.Text.Expression.Builtin.String

/-! A stringPointer call inside an expression preserves the operator stack, saved slots and temporary area. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame located)
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Spec (Code)
open Temps (At)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {last : Nat} {a n : Nat} {k : Success} {st : Stack} {b : UInt8}

namespace Builtin

variable {next : Int64} {target : Int64} {x : String}

theorem addressOf (h : Top w env shadow r loc lines last target st n xs pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.stringPointer
      (s.put .X30 next.toUInt64.toBitVec))) (tag : s.get .X15 = 1)
    (slot : StringAt m.data (s.get .X17) x) (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t b, Top w env shadow r loc lines last target st n xs next t b ∧
      t.get .X17 = address (s.get .X17) ∧ StringAt b.data (s.get .X17) x ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨q,a,fq,lr,run,kq,first⟩ := Pointer.call h.active bl (gas+3) plain
  rw [tag,ite_eq_left (by decide)] at run
  obtain ⟨t,b,ft,last',ptr,kt,second⟩ := Pointer.compute run lr gas
  rw [fq.reg _ (by decide)] at ptr
  have fr : Frame s t Pointer.changes := (fq.weaken (by decide)).trans (ft.weaken (by decide))
  have k := kq.trans kt
  have after : At n next t b := ⟨last'.here.rep,h.machine.area.upper k⟩
  exact ⟨t,b,h.move fr after k,ptr,slot.keep k,first.trans second⟩

end Builtin
end GWBasic.Proofs.Text.Expression
