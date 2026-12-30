import GWBasic.AArch64.Console
import GWBasic.Proofs.AArch64.Labels

namespace GWBasic.Proofs.Text

open AArch64

private def ret : Kraken.AArch64.Instr := ⟨.W64, .RET (Machine.reg .X30)⟩

/-- The first block is shared by command lines, INPUT and LINE INPUT. -/
def entryCode : List Kraken.AArch64.Instr :=
  (Interpreter.submitLineFor true).filterMap fun d => match d with
    | .instr i => some i
    | _ => none

/-- All named devices are installed. Conversely, every intercepted PC
contains a RET. Neither an ordinary branch nor a BL can be intercepted. -/
private def installed (p : Except String (Machine.Image × Int64)) : Bool :=
  p.toOption.any fun (code, poll) =>
    (Port.all.all fun port =>
      (code.labels.label? port.label).any fun pc =>
        pc != poll && code.ports[pc]? == some port) &&
    (code.ports.toList.all fun (pc, _) => code.code[index pc]? == some ret) &&
    code.labels.label? "submitLine" == some (offset 2) &&
    code.code.toList.take entryCode.length == entryCode

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 68000 in
private theorem linked : installed Console.image = true := by
  unfold Console.image
  -- Append each block once when the kernel reduces the quotation.
  conv =>
    lhs
    arg 1
    arg 1
    unfold Interpreter.textCode Interpreter.mkInterpreter Interpreter.textLanguage
    simp only [List.append_assoc]
  decide +kernel

theorem image_ok : Console.image.isOk = true := by
  have h := linked
  generalize Console.image = p at *
  cases p with
  | error => contradiction
  | ok => rfl

variable {code : Machine.Image} {poll : Int64}

private theorem layout (loaded : Console.image = .ok (code, poll)) :
    (((∀ p ∈ Port.all, ∃ pc, code.labels.label? p.label = some pc ∧
        pc ≠ poll ∧ code.ports[pc]? = some p) ∧
      (∀ kv ∈ code.ports.toList, code.code[index kv.1]? = some ret)) ∧
      code.labels.label? "submitLine" = some (offset 2)) ∧
      code.code.toList.take entryCode.length = entryCode := by
  have h := linked
  rw [loaded] at h
  change ((_ && _ && _ && _) = true) at h
  simpa only [Bool.and_eq_true, List.all_eq_true, Option.any_eq_true,
    bne_iff_ne, beq_iff_eq] using h

theorem device_ret (loaded : Console.image = .ok (code, poll)) {pc : Int64} {p : Port}
    (port : code.ports[pc]? = some p) :
    code.code[index pc]? = some ⟨.W64, .RET (Machine.reg .X30)⟩ :=
  (layout loaded).1.1.2 (pc,p) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr port)

theorem port_installed (loaded : Console.image = .ok (code, poll)) (p : Port) :
    ∃ pc, code.labels.label? p.label = some pc ∧ pc ≠ poll ∧ code.ports[pc]? = some p :=
  (layout loaded).1.1.1 p (by cases p <;> decide)

theorem entry_fetch (loaded : Console.image = .ok (code, poll))
    (i : Nat) (h : i < entryCode.length) : code.code[i]? = entryCode[i]? := by
  have eq := congrArg (fun xs => xs[i]?) (layout loaded).2
  simpa only [List.getElem?_take, h, ↓reduceIte, Array.getElem?_toList] using eq

theorem entry_vectors (loaded : Console.image = .ok (code, poll)) :
    code.code[0]? = some ⟨.W64, .B (.label "submitLine")⟩ ∧
    code.labels.label? "submitLine" = some (offset 2) ∧
    code.code[1]? = some ⟨.W64, .B (.label "break")⟩ :=
  ⟨(entry_fetch loaded 0 (by decide +kernel)).trans (by decide +kernel),
    (layout loaded).1.2, (entry_fetch loaded 1 (by decide +kernel)).trans (by decide +kernel)⟩

end GWBasic.Proofs.Text
