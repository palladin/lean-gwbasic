import Reference.AArch64.Code
import Reference.AArch64.Representation

namespace GWBasic.Reference.AArch64

open Kraken.AArch64 (MachineState)

def listingBase : UInt64 := 0x1000

/-- The loader allocates exactly 26 words for BASIC's mutable variables. -/
def zeroSlots : List UInt8 := List.replicate (26 * 8) 0

inductive LoadError where
  | encoding (error : EncodingError)
  | addressOverflow
  deriving Repr, DecidableEq

/-- Load the same interpreter for every listing, with a separate read-only data image.
The one-past-the-end address must fit because PRINT increments X19 before checking X22. -/
def load (program : Listing) : Except LoadError MachineState :=
  match encode program with
  | .error e => .error (.encoding e)
  | .ok image =>
    if listingBase.toNat + image.size < 2^64 then
      let count := UInt64.ofNat program.statements.length
      .ok {
        pc := executable.startAddr
        data := {
          regs := { X19 := listingBase, X20 := listingBase, X21 := count, X22 := count }
          dmem := Mem.storeBytes (image.data.toList.At listingBase.toBitVec) envBase zeroSlots
        }
      }
    else .error .addressOverflow

/-- Inspect the table in Kraken memory through its base and count registers. -/
def readLine? (s : MachineState) (i : Nat) : Option Line :=
  if i < s.data.regs.X21.toNat then
    let address := s.data.regs.X20.toBitVec + BitVec.ofNat 64 (i * Record.byteSize)
    let bytes := Mem.loadBytes s.data.dmem address Record.byteSize
    (bytes.bind Record.read?).bind Record.toLine?
  else none

/-- Run one instruction with Kraken's concrete evaluator. -/
def cpu (s : MachineState) : Except String MachineState :=
  (Kraken.AArch64.Executable.step executable s .done).run 0

end GWBasic.Reference.AArch64
