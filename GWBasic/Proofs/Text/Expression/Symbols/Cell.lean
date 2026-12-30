import GWBasic.Proofs.Text.Expression.Symbols.Source
import GWBasic.Proofs.Text.Expression.Scanned
import GWBasic.Proofs.Text.ReadNumber
import GWBasic.Proofs.Interactive.Conversion.Warnings

/-! A resolved numeric cell uses packed storage. String cells start with a byte count and preserve arbitrary payload bytes. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}


open Entry.Packed (width)
open Entry.Packed renaming bytes → count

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
