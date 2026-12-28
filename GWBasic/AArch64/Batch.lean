import GWBasic.Core.Batch
import GWBasic.AArch64.Execution
import GWBasic.AArch64.Checked

namespace GWBasic.AArch64

-- Allow a complete LIST of the workspace within one statement.
def fileSlice := 64 * slice

def batchWith (gas : Nat) : Core.Batch.Driver Kraken.AArch64.MachineState where
  initial := Machine.initial
  submit := Machine.submit
  step := advance (Machine.transition .file program)
    (fun _ t => t) (fun _ t => t) (fun v => { v with pc := offset 1 }) gas none

def batch := batchWith fileSlice

end GWBasic.AArch64
