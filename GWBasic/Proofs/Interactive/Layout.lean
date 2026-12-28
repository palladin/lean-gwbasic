import GWBasic.Proofs.Interactive.Site
import GWBasic.Proofs.Interactive.EntryCode

/-! Link the proof-time index to the actual Kraken quotation. Checking
the entire code and device map once keeps individual instruction proofs
independent of the size of the decoder and loader. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64

def installed (image : Machine.Image) : Bool :=
  image.code.size == codeSize && image.code.toList == Image.pages.flatten &&
    image.ports.toList == Image.ports.toList &&
    Image.labels.all (fun (name, destination) => image.labels.label? name == some destination)

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 32000 in
private theorem linked :
    (checkedProgram.toOption.any fun g => installed g.image) = true := by
  decide +kernel

theorem layout : installed program = true := by
  have ok := linked
  rw [interpreter_loaded] at ok
  exact ok

private theorem facts :
    ((program.code.size = codeSize ∧ program.code.toList = Image.pages.flatten) ∧
    program.ports.toList = Image.ports.toList) ∧
    ∀ p ∈ Image.labels, program.labels.label? p.1 = some p.2 := by
  simpa only [installed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using layout

theorem size : program.code.size = codeSize := facts.1.1.1

theorem atPC (pc : Int64) (h : index pc < codeSize) :
    program.code[index pc]? = some (opcode pc) ∧ program.ports[pc]? = portAt pc := by
  have bound : index pc < program.code.size := by rw [size]; exact h
  have fetch := Array.getElem?_eq_getElem bound
  have someOp : Image.atIndex (index pc) = some program.code[index pc] := by
    rw [← Image.flatten_lookup, ← facts.1.1.2, Array.getElem?_toList, fetch]
  constructor
  · rw [fetch, opcode, someOp]; rfl
  · exact (Std.TreeMap.equiv_iff_toList_eq.mpr facts.1.2).getElem?_eq

theorem target (name : String) (pc : Int64) (h : (name, pc) ∈ Image.labels) :
    program.labels.label? name = some pc :=
  facts.2 _ h

end GWBasic.Proofs.Interactive.Entry
