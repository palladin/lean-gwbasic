import GWBasic.Proofs.Text.Assignment.Select

/-! Evaluate subscripts and select a scalar bank or the named variable table before looking at the equals sign. -/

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

variable {ret : Int64} {caller : Caller} {nextAt : Destination} {zs : Code}


theorem parse (fuel : Nat) : Parse P fuel :=
  (recursion (P:=P) Control.Repair.correction (Expression.named Control.Repair.correction)
    (Binary.infixCase (Binary.applyOp Control.Repair.correction)) fuel).1

theorem afterNameWith (found : Found P w shadow r loc lines last ret caller pending nextAt) :
    AfterName P w shadow r loc lines last false ret zs pending
      (resolveTarget w loc nextAt (rest zs)) caller := by
  intro env dst ptr sym xs n s m gas ctx h id mode width len used enough
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨t,u,fr,top,zero,eq⟩ := bracket h j
  rw [eq]
  by_cases paren : head xs = 40
  · rw [ite_eq_left paren] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens paren
    obtain ⟨_,_,hi⟩ := h.input.punct (by decide)
    rw [hi,Evaluation.indexed]
    apply Symbols.indexed Control.Repair.correction (parse (4*(args ts).length+3)) pending _ used top
      (by rw [hi,List.length_cons];omega) (by change budget {} _ + 475000 ≤ j;omega)
    intro env' ys ix target' n' s' m' g nonempty bounds consumed selected count room low
    have array : sym.scalar ix = none := by
      cases ix with
      | nil => exact False.elim (nonempty rfl)
      | cons => rfl
    rw [←consumed.next]
    exact select found selected id bounds array count low
  rw [ite_eq_right paren] at top
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr paren
  rw [Evaluation.scalar no]
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨q,fq,path⟩ := scalarGate (dim:=false) (sym:=sym) ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans len) id.small.2
  obtain ⟨g,b,le,hb,kb,eb⟩ := top.machine.walk path l
  have ready := top.move fq hb kb
  rw [eb]
  rw [←used.next]
  by_cases scalar : (sym.scalar []).isSome
  · rw [scalarPC,ite_eq_right (by decide),ite_eq_left scalar] at ready
    exact fixedSlot found ready id scalar ((fq.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans width)) (by omega)
  rw [scalarPC,ite_eq_right (by decide),ite_eq_right scalar] at ready
  exact select found ready id (by simp [Indices]) (by simpa using scalar)
    ((fq.reg _ (by decide)).trans zero) (by omega)

theorem afterName :
    AfterName P w shadow r loc lines last false textpc%L.storeNamed_8 zs pending
      (resolved w loc lines (rest zs)) :=
  afterNameWith (nextAt:=rhs w loc lines) (fun h place addr width enough =>
    right h place addr width enough)

end GWBasic.Proofs.Text.Assignment
