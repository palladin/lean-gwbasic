import GWBasic.Proofs.Interactive.Conversion.Calls
import GWBasic.Proofs.Text.Control.Origin

/-! The two calls convert and checkValue use the same subroutines in
the scanner, assignment and expression code. Transport both the normal
result and an overflow back to the physical console. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located)
open Interactive.Entry.Packed (Holds width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (Calls exitPC Result callRegs)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {pc mid dst : Int64}

theorem Active.convert (a : Active w env shadow loc lines pc s m) (pair : Calls pc mid dst)
    (cut : region.cut dst = true) {v : Spec.Value} (val : Holds s v)
    {kind : Spec.NumericType} (kindReg : s.get .X8 = width kind) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t callRegs ∧
      Active w env shadow loc lines (exitPC (v.coerceTo kind) dst) t u ∧ Result t (v.coerceTo kind) ∧
      Console.cycle .terminal (gas+364) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,le,path,fr,result⟩ := pair.run val kindReg gas
  have final : region.cut (exitPC (v.coerceTo kind) dst) = true := by
    cases v.coerceTo kind <;> first | exact cut | exact (by decide +kernel : region.cut textpc%L.overflow = true)
  obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) a.here.rep
    (path.trans (Block.exit final g t))
  exact ⟨g,t,u,le,fr,a.keep fr (a.toLive.move fr rep kept),result,same⟩

end GWBasic.Proofs.Text.Control
