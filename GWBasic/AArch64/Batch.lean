import GWBasic.AArch64.Runner
import GWBasic.Core.Batch

namespace GWBasic.AArch64

open Core

-- Allow a complete LIST of the workspace within one statement.
def fileSlice := 64 * slice

/-- File edits bypass the editor. During RUN the same editor services
INPUT, so an answer cannot be mistaken for another program line. -/
def submit : State → List UInt8 → State
  | .input _ work, line | .running _ work, line => .running none (Machine.submit work line)

def batch : Batch.Driver State where
  initial := initial
  submit := submit
  step := cycleWith program .file fileSlice

end GWBasic.AArch64
