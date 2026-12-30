import GWBasic.Proofs.Text.Expression.Symbols.Heap.Access
import GWBasic.Proofs.Text.Expression.Symbols.Resolve
import GWBasic.Proofs.Text.Control.Messages

/-! Finish resolution of an existing name, including the precise error on an invalid subscript. -/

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


theorem finish (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs resolved s m) (name : row.name = sym) (rec : Record s row older)
    (part : List.IsSuffix (row::older) env.bindings)
    (found : env.lookup sym (!ix.isEmpty) = some row) (idx : row.offset ix = pure j)
    (lt : j < row.cells.size) (pos : s.get .X19 = .ofNat 64 (position row older j))
    (ty : s.get .X15 = tag sym.kind) (low : budget st xs+1304 ≤ gas)
    (cont : Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done) :
    Matches (Related P) (done env (env.state w pending) (row,j))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 4
  obtain ⟨t,u,ft,top,_,eq⟩ := release h g
  obtain ⟨kind,cell⟩ := (rec.same ft.mem).cell lt
  rw [name] at kind cell
  rw [eq]
  exact cont row j top ((ft.reg _ (by decide)).trans pos)
    (by rw [kind];exact (ft.reg _ (by decide)).trans ty) cell
    ⟨name,found,idx,lt,older,part,rfl⟩ (by omega)

theorem existing (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs hit s m) (q : Query ptr false sym ix s) (rec : Record s row older)
    (part : List.IsSuffix (row::older) env.bindings) (key : keyOf sym ix row) (lim : Indices ix)
    (found : env.lookup sym (!ix.isEmpty) = some row)
    (addr : s.get .X27 = .ofNat 64 (start row older)) (base : s.get .X19 = .ofNat 64 (start row older))
    (low : budget st xs+1322 ≤ gas)
    (cont : Resolved P w shadow r loc lines last dst ret st n xs sym ix pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (resolve w sym ix) done)
      (Console.cycle .terminal gas (.running none m)) := by
  have name : row.name = sym := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp key).1
  obtain ⟨g,rfl⟩ := splitGas gas 18
  obtain ⟨l,t,u,pc,le,ft,top,out,eq⟩ := access h q rec name lim addr base g
  rw [eq,resolve,Action.bind,Action.environment]
  simp only [found,Action.bind,specOffset rec.fields.2.2.2.1 lim]
  generalize off : offset ix row.dimensions = ans at out ⊢
  cases out with
  | error =>
    exact Control.Messages.badSubscript.message top.active pending (by
      change 148+3*22 ≤ l;unfold budget at low;omega)
  | ok lt pos =>
    exact finish top name (rec.same ft.mem) part found
      (by rw [specOffset rec.fields.2.2.2.1 lim,off];rfl) lt pos ((ft.reg _ (by decide)).trans q.kind) (by omega) cont

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
