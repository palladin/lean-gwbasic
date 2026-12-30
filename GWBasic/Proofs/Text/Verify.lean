import GWBasic.Proofs.Text.Bridge
import GWBasic.Proofs.Interactive.Verify

/-! Resolve each address against the extended quotation. The shared
instruction prover checks each generated lemma against the full image.
The poll marker has separate semantics and cannot use a normal step. -/

namespace GWBasic.Proofs.Text.Block

open Lean Elab Command AArch64 ImageIndex
open Interactive.Entry

def atInstruction (pc : Int64) (s : CPU.State) :=
  CPU.transition .terminal code {s with pc}

theorem fetch (pc : Int64) (ok : index pc < ImageIndex.codeSize) (s : CPU.State) :
    atInstruction pc s =
      decode code.labels ImageIndex.codeSize (index pc) (ImageIndex.opcode pc) { s with pc }
        (match ports[pc]? with
         | none => .internal
         | some p => event .terminal p (CPU.byte (s.get .X0))) := by
  obtain ⟨ins, port⟩ := ImageIndex.atPC pc ok
  rw [← ImageIndex.size]
  simp only [atInstruction, CPU.transition, ins, observe, port, decode]
  cases CPU.rule code.labels code.code.size (index pc) (ImageIndex.opcode pc) <;> rfl

private def proofTarget : Verify.Target :=
  ⟨code, ``atInstruction, ``fetch, ``ImageIndex.target, ``ImageIndex.codeSize⟩

def address (id : Ident) : Except String Nat :=
  Site.resolveIn code id.getId.eraseMacroScopes

macro:max "textpc%" id:ident : term => do
  match address id with
  | .error msg => Macro.throwErrorAt id msg
  | .ok pc => return Syntax.mkNumLit (toString pc)

macro:max "textstep%" id:ident : term => do
  let .str (.str ns "L") label := id.getId.eraseMacroScopes
    | Macro.throwErrorAt id "Expected an instruction label"
  match Site.resolveIn code (.str `L label) with
  | .ok pc => return mkIdent (.str ns s!"textAt{pc}")
  | .error msg => Macro.throwErrorAt id msg

elab "verify_text " lo:ident " .. " hi:ident : command => do
  let start ← ofExcept (address lo)
  let stop ← ofExcept (address hi)
  unless start % 4 == 0 && stop % 4 == 0 && start ≤ stop do
    throwError "Expected increasing, aligned program counters"
  for addr in [start : stop + 1 : 4] do
    let some ins := code.code[addr / 4]? | throwError "Invalid PC {addr}"
    Verify.step proofTarget (mkIdent s!"textAt{addr}".toName) addr ins

end GWBasic.Proofs.Text.Block
