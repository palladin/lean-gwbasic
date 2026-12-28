import GWBasic.AArch64.Machine

/-! Validate the fixed interpreter's instruction forms and branch targets
once, before execution. The CPU simulation proves every accepted form
has a rule for the original Kraken instruction. -/

namespace GWBasic.AArch64

open Kraken.AArch64 (Instr XReg RegOrSp RegOrZr RegWidth)

/-- A valid PC is aligned to an instruction in the image. -/
def addressOK (size : Nat) (p : Int64) : Bool :=
  decide (0 ≤ p.toInt ∧ p.toInt < 4 * (size : Int) ∧ p.toInt % 4 = 0)

/-- General writes must preserve link registers, workspace pointers,
the native device area and registers reserved by the platform ABI. -/
def ordinary (r : XReg) : Prop :=
  r ≠ .X30 ∧ r ≠ .X28 ∧ r ≠ .X25 ∧ r ≠ .X27 ∧ r ≠ .X26 ∧ r ≠ .X18 ∧ r ≠ .X29

instance (r : XReg) : Decidable (ordinary r) := by unfold ordinary; infer_instance

namespace Machine

@[match_pattern] abbrev reg {w : RegWidth} (r : XReg) : RegOrZr w := .low (.reg r) w
@[match_pattern] abbrev base {w : RegWidth} (r : XReg) : RegOrSp w := .low (.reg r) w
@[match_pattern] abbrev zr : RegOrZr .W64 := .low .XZR .W64

def targetOK (L : Kraken.Labels) (n : Nat) (name : String) : Bool :=
  (L.label? name).any (addressOK n)

def admissible (L : Kraken.Labels) (n i : Nat) : Instr → Bool
  | ⟨.W64, .B (.label name)⟩ => targetOK L n name
  | ⟨.W64, .BL (.label name)⟩
  | ⟨.W64, .B_cond .EQ (.label name)⟩ | ⟨.W64, .B_cond .NE (.label name)⟩
  | ⟨.W64, .B_cond .CS (.label name)⟩ | ⟨.W64, .B_cond .CC (.label name)⟩ =>
    decide (i + 1 < n) && targetOK L n name
  | ⟨.W64, .RET (reg r)⟩ => decide (r = .X30 ∨ r = .X28)
  | ⟨.W64, .ORR_s (reg r) zr ⟨reg a, k, .LSL⟩⟩ =>
    decide (k = 0 ∧ i + 1 < n ∧ ((r = .X28 ∧ a = .X30) ∨ ordinary r))
  | ⟨.W32, .LDRB (reg r) ⟨base .X27, .imm ⟨.int64 k, none⟩⟩⟩ =>
    decide (i + 1 < n ∧ ordinary r ∧ k = 0)
  | ⟨.W32, .STRB (reg _) ⟨base .X27, .imm ⟨.int64 k, none⟩⟩⟩ =>
    decide (i + 1 < n ∧ k = 0)
  | ⟨.W64, .ADD_e (base .X27) (base .X25) (.ext ⟨⟨.W32, reg _⟩, ⟨.UXTH, .E0⟩⟩)⟩
  | ⟨.W64, .SUBS_e zr (base _) (.imm ⟨.int64 _, .S0⟩)⟩
  | ⟨.W64, .SUBS_s zr (reg _) ⟨reg _, _, .LSL⟩⟩ => decide (i + 1 < n)
  | ⟨.W64, .MOVZ (reg r) (.int64 _) .LSL0⟩
  | ⟨.W64, .ADD_e (base r) (base _) (.imm ⟨.int64 _, .S0⟩)⟩
  | ⟨.W64, .SUB_e (base r) (base _) (.imm ⟨.int64 _, .S0⟩)⟩
  | ⟨.W64, .ADD_s (reg r) (reg _) ⟨reg _, _, .LSL⟩⟩
  | ⟨.W64, .SUB_s (reg r) (reg _) ⟨reg _, _, .LSL⟩⟩
  | ⟨.W64, .UMULH (reg r) (reg _) (reg _)⟩
  | ⟨.W64, .MADD (reg r) (reg _) (reg _) zr⟩
  | ⟨.W64, .MADD (reg r) (reg _) (reg _) (reg _)⟩
  | ⟨.W64, .MSUB (reg r) (reg _) (reg _) (reg _)⟩
  | ⟨.W64, .UDIV (reg r) (reg _) (reg _)⟩ => decide (i + 1 < n ∧ ordinary r)
  | _ => false

end Machine

def supported (image : Machine.Image) (i : Nat) (ins : Instr) : Bool :=
  Machine.admissible image.labels image.code.size i ins

def valid (image : Machine.Image) : Bool :=
  decide (2 ≤ image.code.size ∧ image.code.size < 65536) &&
    image.code.toList.zipIdx.all fun (ins, i) => supported image i ins

structure Checked where
  image : Machine.Image
  valid : AArch64.valid image

def checkedProgram : Except String Checked := do
  let image ← Machine.indexCode Interpreter.code
  if h : valid image then return ⟨image, h⟩
  for i in [:image.code.size] do
    let some ins := image.code[i]? | throw "Invalid interpreter PC"
    unless supported image i ins do
      throw s!"Unsupported instruction at {offset i}: {Kraken.AArch64.print [.instr ins]}"
  throw "Invalid interpreter size"

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
/-- The actual quoted program loads and passes every instruction check. -/
theorem checkedProgram_ok : checkedProgram.isOk = true := by decide +kernel

private def verified : (x : Except String Checked) → x.isOk = true → {g // x = .ok g}
  | .ok image, _ => ⟨image, rfl⟩
  | .error _, h => nomatch h

/-- Keep lifting and validation out of ordinary kernel reductions.
interpreter_loaded exposes the exact result for proofs about its code. -/
private opaque loaded : {g // checkedProgram = .ok g} :=
  verified checkedProgram checkedProgram_ok

def interpreter : Checked := loaded.val

theorem interpreter_loaded : checkedProgram = .ok interpreter := loaded.property

def program := interpreter.image

end GWBasic.AArch64
