import GWBasic.Proofs.Text.Expression.Symbols.Source
import GWBasic.Proofs.Text.Expression.Scanned
import GWBasic.Proofs.Text.ReadNumber
import GWBasic.Proofs.Interactive.Conversion.Warnings

/-! A resolved numeric cell uses packed storage. String cells start with a byte count and preserve arbitrary payload bytes. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Spec (Code Datum NumericType)
open Entry.Packed renaming bytes → count

variable {w shadow : Spec.Workspace} {env : Runtime} {pc target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {n i last : Nat} {r : Fragment}
  {xs : Code} {c : Char} {letter : Fin 26} {st : Stack} {v : Datum}

inductive Cell (s : CPU.State) (i : Nat) : Datum → Prop
  | num {v : Spec.Value} (fit : i + count v.kind ≤ 65536)
      (buf : bytesAt s i (valueBytes (storageValue v))) : Cell s i (.num v)
  | str {x : String} (fit : i+256 ≤ 65536) (short : x.length ≤ 255)
      (bytes : ∀ c ∈ x.toList, c.toNat ≤ 255)
      (buf : bytesAt s i (x.length.toUInt8 :: Variables.chars x)) : Cell s i (.str x)

def typeOf : Datum → Option NumericType
  | .num x => some x.kind
  | .str _ => none

theorem scalar (h : Top w env shadow r loc lines last target st n xs pc s m)
    (letter : Fin 26) (ty : NumericType) :
    let v := w.vars.read ⟨initial letter,ty⟩
    Cell s (slot letter ty) (.num v) ∧ v.kind = ty := by
  have mem := h.active.stored
  have kind := mem.typed letter ty
  have buf := mem.values letter ty
  unfold Interactive.scalar at kind buf
  rw [storageValue_kind,←h.active.saved.cells] at kind
  rw [←h.active.saved.cells] at buf
  change (w.vars.read ⟨initial letter,ty⟩).kind = ty at kind
  refine ⟨.num ?_ buf,kind⟩
  rw [kind]
  cases ty <;> simp only [slot,count] <;> omega

end GWBasic.Proofs.Text.Expression.Symbols
