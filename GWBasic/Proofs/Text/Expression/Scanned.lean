import GWBasic.Proofs.Text.Expression.Registers
import GWBasic.Proofs.Text.ScanRegion

/-! Lift a checked scanner or arithmetic subroutine to physical expression execution. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)
open Temps (At)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming exec → scanRun

variable {s t : CPU.State} {m : MachineState} {pc dst : Int64} {n i gas : Nat}

theorem scanned (h : At n pc s m) (path : scanRun gas pc s = scanRun i dst t)
    (exit : region.cut dst = true := by decide +kernel) :
    ∃ u, At n dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal i (.running none u) := by
  obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.rep (path.trans (Block.exit exit i t))
  exact ⟨u,⟨rep,h.area.upper kept⟩,kept,same⟩

end GWBasic.Proofs.Text.Expression
