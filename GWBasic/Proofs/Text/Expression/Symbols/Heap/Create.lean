import GWBasic.Proofs.Text.Expression.Symbols.Heap.Commit

/-! Allocation charges name lookup to occupied bytes and initialization to the remaining free bytes. -/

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


def reserve (st : Stack) (xs : Code) (env : Runtime) :=
  budget st xs + 25000 + 4*(60300-occupied env.bindings)

theorem allowance (st : Stack) (xs : Code) (fit : occupied env.bindings ≤ 60300) :
    reserve st xs env + 7*occupied env.bindings + 5 ≤ budget st xs + 475000 := by
  unfold reserve; omega

theorem create (repair : Correction P) (action : Action.Done Binding)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n xs textpc%L.sizeSymbol s m)
    (q : Query ptr dim sym ix s) (id : Label r last ptr sym) (lim : Indices ix)
    (missing : env.lookup sym (!ix.isEmpty) = none) (low : reserve st xs env ≤ gas+2)
    (cont : ∀ {g t u}, Top w (insert env sym ix) shadow r loc lines last target (ctx.stack ptr dim sym ix)
        n xs resolved t u →
      t.get .X19 = .ofNat 64 (start (fresh sym ix) env.bindings+56) → t.get .X15 = tag sym.kind →
      budget st xs+1304 ≤ g → Matches (Related P) (action (insert env sym ix) (env.state w pending) (fresh sym ix))
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (allocate w sym ix) action)
      (Console.cycle .terminal gas (.running none m)) := by
  unfold reserve at low
  obtain ⟨j,rfl⟩ := splitGas gas 10
  obtain ⟨g,t,u,le,top,query,amt,eq⟩ := calculate h q lim j
  obtain ⟨l,rfl⟩ := splitGas g 8
  obtain ⟨a,z,b,la,guarded,request,size,old,pos,ea⟩ := capacity top query lim amt l
  rw [eq,ea,allocate_eq action missing]
  by_cases ok : space w env sym ix
  case neg =>
    rw [ite_eq_right ok] at guarded ⊢
    exact Control.Active.fail repair .memory guarded.active pending (by unfold budget at low;omega)
  rw [ite_eq_left ok] at guarded ⊢
  have pay : budget st xs + 1304 + (cost sym ix + 2) ≤ a := by
    have := id.small
    unfold cost payloadSize
    unfold space at ok
    omega
  obtain ⟨f,rfl⟩ := splitGas a (cost sym ix + 2)
  obtain ⟨out,c,hc,atCell,ty,ec⟩ := commit guarded request size lim old missing ok id (pos ok) f
  rw [←Nat.add_assoc f,ec]
  exact cont hc atCell ty (by omega)

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
