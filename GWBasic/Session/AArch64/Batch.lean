import GWBasic.Session.Batch
import GWBasic.Session.Engine.Run

namespace GWBasic.Session.Batch

-- Allow a complete LIST of the workspace within one statement.
def slice := 64 * Engine.slice

def modelWith (gas : Nat) : Driver Engine.State where
  initial := {}
  submit := Engine.submit
  step := Engine.advance (Engine.transition .file Engine.program)
    (fun _ s => s) (fun _ s => s) (fun w => { w with pc := Engine.offset 1 }) gas none

def krakenWith (gas : Nat) : Driver Kraken.AArch64.MachineState where
  initial := Engine.Machine.initial
  submit := Engine.Machine.submit
  step := Engine.advance (Engine.Machine.transition .file Engine.program)
    (fun _ t => t) (fun _ t => t) (fun v => { v with pc := Engine.offset 1 }) gas none

def model := modelWith slice
def kraken := krakenWith slice

end GWBasic.Session.Batch
