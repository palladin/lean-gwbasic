import GWBasic.Proofs.Text.Expression.Symbols.Heap.Missing

/-! Universal name resolution starting at selectName, for every workspace satisfying the representation invariant. -/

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

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


theorem correct (repair : Correction P) : Resolve P := by
  intro w shadow env r loc lines last dst ret st ptr sym ix n xs s m gas target ctx pending done
    id lim h rank low cont
  have fit := h.active.saved.fits
  have enough := Nat.le_trans (allowance st xs (env:=env) (by omega)) low
  obtain ⟨g,t,u,le,top,q,found,eq⟩ := lookup h id lim rank enough
  rw [eq]
  generalize ans : env.lookup sym (!ix.isEmpty) = result at found top
  cases found with
  | none => exact missing repair top q id lim ans le cont
  | some record part key ptr pos =>
    exact existing top q record part key lim ans ptr pos (by unfold reserve at le;omega) cont

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
