import GWBasic.Proofs.Text.Assignment.Right
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Correct

/-! Both paths through symbol lookup select the exact address and width used by the assignment. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}

variable {target ret : Int64} {ptr : Nat} {caller : Caller}
  {ctx : Symbols.Context {caller} dst ret} {nextAt : Destination}

/-- After lookup the statement receives the exact destination and its type.
The caller can retain a register and its workspace through nested subscripts. -/
def Found (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (ret : Int64) (caller : Caller)
    (pending : Spec.Pending) (nextAt : Destination) : Prop :=
  ∀ {dst env n xs s m sym ix pos gas},
    Top w env shadow r loc lines last dst {caller} n xs ret s m →
    Place env sym ix pos → s.get .X19 = .ofNat 64 pos → s.get .X15 = tag sym.kind →
    budget {} xs+1300 ≤ gas →
    Matches (Related P) (nextAt (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m))


theorem selectedKind (saved : Saved w env shadow s m) (chosen : Symbols.Selected env sym ix row j pos) :
    typeOf (row.cells[j]?.getD sym.zero) = sym.kind := by
  obtain ⟨older,⟨newer,eq⟩,_⟩ := chosen.address
  have fit := saved.fits
  have all := saved.variables.bindings
  rw [←eq,totals] at fit
  rw [←eq] at all
  have mem : Variables.entry (Variables.view s) row older := by
    clear fit eq
    induction newer with
    | nil => exact all.1
    | cons b tail ih => exact ih all.2
  have record : Heap.Record s row older := ⟨by omega,mem⟩
  rw [←chosen.name]
  exact (record.cell chosen.valid).1

theorem select (found : Found P w shadow r loc lines last ret caller pending nextAt)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym ix)
    n xs textpc%L.selectName s m) (id : Label r last ptr sym) (bounds : Indices ix)
    (array : sym.scalar ix = none) (count : s.get .X7 = .ofNat 64 ix.length)
    (enough : budget {} xs+475000 ≤ gas) :
    Matches (Related P) (resolveTarget w loc nextAt (rest xs) env (env.state w pending) (sym,ix,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  simp only [resolveTarget,array,Option.isNone_none,ite_true]
  apply Heap.correct Control.Repair.correction ctx pending _ id bounds h count enough
  intro env' i t u g b j top addr width cell chosen low
  rw [selectedKind top.active.saved chosen] at width
  exact found top (.named array chosen) addr width low

theorem fixedSlot (found : Found P w shadow r loc lines last ret caller pending nextAt)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr false sym [])
    n xs textpc%L.skipNameSpace_40 s m) (id : Label r last ptr sym)
    (scalarCase : (sym.scalar []).isSome) (width : s.get .X15 = tag sym.kind)
    (enough : budget {} xs+1316 ≤ gas) :
    Matches (Related P) (resolveTarget w loc nextAt (rest xs) env (env.state w pending) (sym,[],args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 12
  obtain ⟨letter,ty,ok,g,a,b,le,hb,pos,code,eb⟩ := Symbols.bank h id scalarCase width j
  obtain ⟨q,rfl⟩ := splitGas g 4
  obtain ⟨t,u,fr,top,_,eu⟩ := release hb q
  have kind := scalarKind ok
  rw [eb,eu]
  simp only [resolveTarget,ok,Option.isNone_some,Bool.false_eq_true,ite_false]
  apply found top (.bank letter ty ok kind) ((fr.reg _ (by decide)).trans pos) _ (by omega)
  rw [kind]
  exact (fr.reg _ (by decide)).trans code

end GWBasic.Proofs.Text.Assignment
