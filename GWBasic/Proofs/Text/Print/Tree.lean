import GWBasic.Proofs.Text.Print.Glyph

/-! Generate proof terms for a contiguous subtree. The kernel checks the comparison, both branch targets and every byte against the actual loaded quotation. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Entry.Extended.Diagnostic (Message exec more region)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs cs : List UInt8} {b : UInt8} {rs : List XReg}


open Lean

private theorem nextLabel :
    ImageIndex.code.labels.label? "displayNext" = some textpc%L.displayNext :=
  ImageIndex.target _ _ (by decide +kernel)

private def forkProof (pc lo h upper : Nat) (name : String) (a b : TSyntax `term) : MacroM (TSyntax `term) := do
  return ← `(fork $(quote pc) $(quote upper) $(quote lo) $(quote h)
    (by intro s;rw [Block.fetch _ (by decide)];rfl)
    (by
      intro s
      rw [Block.fetch _ (by decide)]
      exact Entry.conditional {s with pc := $(quote (pc+4))} (n:=ImageIndex.codeSize)
        (i:=$(quote ((pc+4)/4))) .CS (·.ge) (fun h => h.ge) rfl
        (ImageIndex.target $(quote name) $(quote upper) (by decide +kernel)) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide) $a $b)

private def proveRange (pc lo : Nat) : Nat → MacroM (TSyntax `term × Nat)
  | 0 => do
    let bytes := glyph lo
    let exit := pc + 8 * bytes.length
    let nums : Array (TSyntax `term) := bytes.toArray.map fun b => quote b.toNat
    let proof ← `(leaf $(quote pc) $(quote exit) $(quote lo) [$nums,*]
      (by decide +kernel) (by emit_text_bytes)
      (by
        intro s
        rw [Block.fetch _ (by decide)]
        exact Entry.jump {s with pc := $(quote exit)} (n:=ImageIndex.codeSize)
          (i:=$(quote (exit/4))) nextLabel (by decide)) (by decide +kernel))
    return (proof,exit+4)
  | h+1 => do
    let mid := lo + 2^h
    let name := "glyph_" ++ toString mid
    let (a,upper) ← proveRange (pc+8) lo h
    let (b,exit) ← proveRange upper mid h
    let proof ← forkProof pc lo h upper name a b
    return (proof,exit)

macro "glyph_tree " label:ident lo:num depth:num : term => do
  let .ok pc := Block.address label | Macro.throwErrorAt label "Unknown CP437 entry"
  return (← proveRange pc lo.getNat depth.getNat).1

macro "glyph_join " label:ident lo:num h:num a:ident b:ident : term => do
  let .ok pc := Block.address label | Macro.throwErrorAt label "Unknown CP437 entry"
  let name := "glyph_" ++ toString (lo.getNat + 2^h.getNat)
  let some upper := ImageIndex.code.labels.label? name | Macro.throwErrorAt label "Unknown branch"
  forkProof pc lo.getNat h.getNat upper.toInt.toNat name a b

end GWBasic.Proofs.Text.Print
