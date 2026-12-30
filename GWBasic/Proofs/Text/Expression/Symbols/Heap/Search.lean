import GWBasic.Proofs.Text.Expression.Symbols.Heap.Link

/-! Follow links until the first matching binding or the null pointer. Seven instructions per occupied byte suffice. -/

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


def site (ans : Option Binding) : Int64 := if ans.isSome then hit else textpc%L.makeSymbol

inductive Found (sym : Symbol) (ix : List Nat) (rows : List Binding)
    (s : CPU.State) : Option Binding → Prop
  | none (null : s.get .X19 = 0) : Found sym ix rows s none
  | some {row : Binding} {older : List Binding} (rec : Record s row older) (part : List.IsSuffix (row::older) rows)
      (key : keyOf sym ix row) (pointer : s.get .X27 = .ofNat 64 (start row older))
      (addr : s.get .X19 = .ofNat 64 (start row older)) : Found sym ix rows s (some row)

theorem search (h : Top w env shadow r loc lines last target st n xs textpc%L.matchSymbol s m)
    (q : Query ptr dim sym ix s) (id : Label r last ptr sym) (bounds : Indices ix)
    (links : entries (view s) rows) (fits : occupied rows ≤ 60300) (part : List.IsSuffix rows env.bindings)
    (addr : s.get .X19 = .ofNat 64 (Variables.address rows)) (enough : need+7*occupied rows+1 ≤ gas) :
    let ans := rows.find? (keyOf sym ix)
    ∃ g t u, need ≤ g ∧ Top w env shadow r loc lines last target st n xs (site ans) t u ∧
      Query ptr dim sym ix t ∧ Found sym ix env.bindings t ans ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  induction rows generalizing s m gas with
  | nil =>
    obtain ⟨j,rfl⟩ := splitGas gas 1
    obtain ⟨u,hu,ku,eu⟩ := h.machine.step (textstep%L.matchSymbol _) j
    have zero : s.get .X19 = 0 := addr
    rw [zero,ite_eq_left (by decide)] at hu
    exact ⟨j,s,u,by omega,h.move (rs:=[]) .refl hu ku,q,.none zero,eu⟩
  | cons row older ih =>
    rw [entries] at links
    have record : Record s row older := ⟨fits,links.1⟩
    rw [used] at enough fits
    obtain ⟨j,rfl⟩ := splitGas gas 294
    obtain ⟨l,t,b,le,ft,top,pos,atRow,eq⟩ := inspect h q record id bounds addr j
    dsimp only
    rw [List.find?_cons,eq]
    by_cases key : keyOf sym ix row
    · rw [ite_eq_left key] at top
      rw [key]
      exact ⟨l,t,b,by omega,top,q.keep ft,.some (record.same ft.mem) part key pos atRow,rfl⟩
    rw [ite_eq_right key] at top
    rw [Bool.eq_false_iff.mpr key]
    obtain ⟨k,rfl⟩ := splitGas l 2
    obtain ⟨v,z,fv,hv,kv,addr',ev⟩ := follow top.machine (record.same ft.mem) pos k
    have live := top.move fv hv kv
    have sub : List.IsSuffix older (row::older) := ⟨[row],rfl⟩
    have same : view v = view s := by funext i;simp only [view,CPU.State.read,fv.mem,ft.mem]
    rw [ev]
    exact ih live ((q.keep ft).keep fv) (same.symm ▸ links.2) (by omega) (sub.trans part) addr' (by omega)

theorem lookup (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs textpc%L.selectName s m) (id : Label r last ptr sym) (bounds : Indices ix)
    (rank : s.get .X7 = .ofNat 64 ix.length) (enough : need+7*occupied env.bindings+5 ≤ gas) :
    let ans := env.lookup sym (!ix.isEmpty)
    ∃ g t u, need ≤ g ∧ Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
      n xs (site ans) t u ∧ Query ptr dim sym ix t ∧ Found sym ix env.bindings t ans ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨t,u,top,q,first,eq⟩ := select h rank j
  have fit := top.active.saved.fits
  rw [eq]
  exact search top q id bounds top.active.saved.variables.bindings (by omega) ⟨[],rfl⟩ first (by omega)

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
