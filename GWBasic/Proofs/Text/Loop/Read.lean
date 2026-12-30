import GWBasic.Proofs.Text.Loop.Lookup
import GWBasic.Proofs.Text.ReadNumber
import GWBasic.Proofs.Text.Expression.Segment
import GWBasic.Proofs.Interactive.Loop.Test

/-! Read a packed counter, bound, or stride through the numeric branch of the text interpreter's shared readPacked routine. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry.Packed (Holds width signWord)
open Entry.Flow.Loop (raw rawBound rawOrder heldMan heldExpo keepParams scalarRegs operandsRegs)
open Expression (Path extendStep)
variable {v value : Value} {j : Nat} {initial : Bool}

theorem read (pos : s.get .X19 = .ofNat 64 j) (len : s.get .X15 = width v.kind)
    (buf : bytesAt s j (valueBytes (storageValue v))) (fit : j + Entry.Packed.bytes v.kind ≤ 65536)
    (dst : Int64) (cut : Entry.Scan.Extended.region.cut dst = true := by decide +kernel) :
    ∃ t, Path 59 textpc%L.readPacked (s.put .X30 dst.toUInt64.toBitVec) dst t ∧
      Frame s t scalarRegs ∧ Holds t v := by
  obtain ⟨g,t,_,step,fr,_,val⟩ := Entry.Scan.Extended.Packed.readNumber (v:=storageValue v) 0 dst
    (by rw [storageValue_kind];exact fit) (by rw [storageValue_kind];exact len) pos buf
  exact ⟨t,Path.segment step (by omega) cut,fr,(Entry.Conversion.storage _).mp val⟩

theorem scalar (stored : Stored shadow s) (cells : w.vars = shadow.vars)
    (params : Parameters c s j i kind) :
    (w.vars.read c.name).kind = kind ∧
      bytesAt s (slot i kind) (valueBytes (storageValue (w.vars.read c.name))) := by
  rw [cells,params.name]
  have typed := stored.typed i kind
  unfold Interactive.scalar at typed
  rw [storageValue_kind] at typed
  exact ⟨typed,stored.values i kind⟩

end GWBasic.Proofs.Text.Loop
