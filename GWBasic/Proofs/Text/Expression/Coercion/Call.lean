import GWBasic.Proofs.Text.Expression.Coercion.Byte

/-! Relate BL asByte to Datum.natural 255, including conversion overflow, a type mismatch and a rounded value outside the permitted range. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Coercion

open Calls (Link Slot Space)
open Interactive.Entry.Packed (width)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Conversion (convert checkValue exitPC Stage Checked)
open Spec (Diagnostic Value)
variable {p q cap j : Nat} {next target : Int64} {x : Value} {z : Int16}


theorem byteBound (h : byte v = .ok z) : 0 ≤ z.toInt ∧ z.toInt < 256 := by
  unfold byte at h
  cases eq : integer v with
  | error err => rw [eq] at h;contradiction
  | ok x =>
    rw [eq] at h
    change (if 0 ≤ x.toInt ∧ x.toInt < 256 then Except.ok x else Except.error Diagnostic.illegal) =
      .ok z at h
    split at h
    · cases h;assumption
    · contradiction

theorem byteCall (repair : Correction P) (pending : Spec.Pending) (done : Action.Done Nat)
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (val : Returned s m.data v)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.asByte (s.put .X30 next.toUInt64.toBitVec)))
    (enough : need + 381 ≤ gas) (reserve : 2000000 ≤ need)
    (cont : ∀ {t u i g}, Top w env shadow r loc lines last dst st n xs next t u →
      t.get .X17 = BitVec.ofNat 64 i → i ≤ 255 → need ≤ g →
      Matches (Related P) (done env (env.state w pending) i)
        (Console.cycle .terminal g (.running none u)))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (v.natural 255) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 381
  obtain ⟨_,g,q,final,t,u,le,fr,last',sp,kept,out,run⟩ := callByte h.machine (Space.live h)
    (by have := h.depth;omega) val bl j plain
  rw [run,byte_eq]
  cases eq : byte v with
  | error err =>
    rw [eq] at out
    cases out
    exact (kept.active h.active fr last' sp).fail repair err pending (by omega)
  | ok z =>
    rw [eq] at out
    cases out with
    | ok held =>
      have bounds := byteBound eq
      exact cont (Calls.recover h fr last' sp kept) (valid held bounds.1) (by omega) (by omega)

end Coercion

end GWBasic.Proofs.Text.Expression
