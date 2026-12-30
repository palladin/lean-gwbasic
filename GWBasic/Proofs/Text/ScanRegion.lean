import GWBasic.Proofs.Interactive.Tape

namespace GWBasic.Proofs.Interactive.Entry.Scan

open Core AArch64

abbrev Outcome := Cycle Model.State

namespace Extended

abbrev Outcome := Text.Block.Trace

/-- Scanning, listing, and expression evaluation share the numeric
subroutines. Each caller regains control at its own continuation. -/
private def statementReturn (pc : Int64) : Bool :=
  -- PRINT returns from decimal formatting, magnitude output and USING rounding.
  pc == textpc%L.item_64 || pc == textpc%L.writeSign_16 || pc == textpc%L.usingRounded ||
  -- INPUT conversion and write.
  pc == textpc%L.writeField || pc == textpc%L.fieldEnd ||
  -- FOR header conversions, saved operands and first assignment.
  pc == textpc%L.saveStart || pc == textpc%L.saveLimit || pc == textpc%L.checkStride ||
  pc == textpc%L.saveStart_16 || pc == textpc%L.saveLimit_12 || pc == textpc%L.saveStride_56 ||
  pc == textpc%L.initCounter_20 || pc == textpc%L.initCounter_28 ||
  -- Counter increment and loop test.
  pc == textpc%L.increment_20 || pc == textpc%L.increment_44 ||
  pc == textpc%L.incremented_24 || pc == textpc%L.incremented_32 ||
  pc == textpc%L.loopTest_8 || pc == textpc%L.loopTest_28

def region : Text.Block.Region where
  cut pc := pc == textpc%L.scanned || pc == textpc%L.listEol ||
    pc == textpc%L.overflow || pc == textpc%L.clsMode_12 ||
    pc == textpc%L.asInteger_24 || pc == textpc%L.atomEnd ||
    pc == textpc%L.priority_16 || pc == textpc%L.sumReduce_52 ||
    pc == textpc%L.logicalOperands || pc == textpc%L.typeMismatch ||
    pc == textpc%L.exponentiate_16 || pc == textpc%L.powerSave ||
    pc == textpc%L.powerSplit || pc == textpc%L.roundedFinish_12 ||
    pc == textpc%L.asByte_12 || pc == textpc%L.positiveIndex_16 || pc == textpc%L.signedWord_12 ||
    pc == textpc%L.floorPack_12 || pc == textpc%L.floorSmall_12 || pc == textpc%L.readVariable_16 ||
    pc == textpc%L.stringDigits || pc == textpc%L.stringDigits_8 || pc == textpc%L.valDone ||
    pc == textpc%L.usingFloat || pc == textpc%L.storePacked || pc == textpc%L.storePacked_8 ||
    statementReturn pc

noncomputable def exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Extended

end GWBasic.Proofs.Interactive.Entry.Scan
