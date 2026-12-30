import GWBasic.Proofs.Text.Image

namespace GWBasic.Proofs.Text.ImageIndex

open AArch64

def installed (p : Except String (Machine.Image × Int64)) : Bool :=
  p.toOption.any fun (image, marker) =>
    image.code.size == codeSize && image.code.toList == pages.flatten &&
    image.ports.toList == ports.toList && marker == pollPC &&
    labels.all (fun (name, destination) => image.labels.label? name == some destination)

set_option maxHeartbeats 44000000 in
set_option maxRecDepth 68000 in
private theorem checked : installed Console.image = true := by
  unfold Console.image
  conv =>
    lhs
    arg 1
    arg 1
    unfold Interpreter.textCode Interpreter.mkInterpreter Interpreter.textLanguage
    simp only [List.append_assoc]
  decide +kernel

private theorem facts :
    (((code.code.size = codeSize ∧ code.code.toList = pages.flatten) ∧
    code.ports.toList = ports.toList) ∧ poll = pollPC) ∧
    ∀ p ∈ labels, code.labels.label? p.1 = some p.2 := by
  have ok := checked
  rw [linked] at ok
  change ((_ && _ && _ && _ && _) = true) at ok
  simpa only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using ok

theorem size : code.code.size = codeSize := facts.1.1.1.1
theorem poll_eq : poll = pollPC := facts.1.2

def opcode (pc : Int64) : Kraken.AArch64.Instr :=
  (atIndex (index pc)).getD ⟨.W64, .RET (Machine.reg .X30)⟩

theorem atPC (pc : Int64) (h : index pc < codeSize) :
    code.code[index pc]? = some (opcode pc) ∧ code.ports[pc]? = ports[pc]? := by
  have bound : index pc < code.code.size := by rw [size]; exact h
  have fetch := Array.getElem?_eq_getElem bound
  have someOp : atIndex (index pc) = some code.code[index pc] := by
    rw [← flatten_lookup, ← facts.1.1.1.2, Array.getElem?_toList, fetch]
  constructor
  · rw [fetch, opcode, someOp]; rfl
  · exact (Std.TreeMap.equiv_iff_toList_eq.mpr facts.1.1.2).getElem?_eq

theorem target (name : String) (pc : Int64) (h : (name, pc) ∈ labels) :
    code.labels.label? name = some pc :=
  facts.2 _ h

end GWBasic.Proofs.Text.ImageIndex
