import GWBasic.Proofs.Text.Dimension.Allocate
import GWBasic.Proofs.Text.Evaluation.Lookup

/-! Require dimensions, evaluate each subscript, and allocate the declared array. -/

namespace GWBasic.Proofs.Text.Dimension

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
variable {target ret : Int64} {ptr : Nat} {ctx : Symbols.Context {} dst ret}
  {done : Action.Done Binding} {zs : Code} {letter : Fin 26} {cs : List Char}

variable {action : Action.Done Target}


def Next (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (zs : Code)
    (pending : Spec.Pending) (steps : List Nat) : Prop :=
  ∀ {env ys n s m gas} (binding : Binding), Consumed zs ys →
    Focus w env shadow r loc lines last n ys textpc%L.dimension_16 s m →
    budget {} ys+1300 ≤ gas →
    Matches (Related P) (restOfList w loc lines (rest zs) steps (args ys) env (env.state w pending) binding)
      (Console.cycle .terminal gas (.running none m))

theorem parse (fuel : Nat) : Parse P fuel :=
  (recursion (P:=P) Control.Repair.correction (named Control.Repair.correction)
    (Binary.infixCase (Binary.applyOp Control.Repair.correction)) fuel).1

theorem afterName (cont : Next P w shadow r loc lines last zs pending steps) :
    AfterName P w shadow r loc lines last true textpc%L.dimension_16 zs pending
      (declare w loc lines (rest zs) steps) := by
  intro env dst ptr sym xs n s m gas ctx h id mode width len used enough
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨t,u,fr,top,_,eq⟩ := bracket h j
  rw [eq]
  by_cases paren : head xs = 40
  · rw [ite_eq_left paren] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens paren
    obtain ⟨_,_,hi⟩ := h.input.punct (by decide)
    rw [hi,Evaluation.indexed]
    apply Symbols.indexed Control.Repair.correction (parse (4*(args ts).length+3)) pending _ used top
      (by rw [hi,List.length_cons];omega) (by omega)
    intro env' ys ix target' n' s' m' g nonempty bounds consumed selected count room low
    simp only [declare,List.isEmpty_eq_false_iff.mpr nonempty,Bool.false_eq_true,ite_false]
    apply allocateArray id bounds nonempty selected count low
    intro g t u ready pay
    exact cont _ consumed ready pay
  rw [ite_eq_right paren] at top
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr paren
  rw [Evaluation.scalar no]
  obtain ⟨l,rfl⟩ := splitGas j 5
  obtain ⟨q,fq,path⟩ := scalarGate (dim:=true) (sym:=sym) ((fr.reg _ (by decide)).trans mode)
    ((fr.reg _ (by decide)).trans width) ((fr.reg _ (by decide)).trans len) id.small.2
  obtain ⟨g,b,le,hb,kb,eb⟩ := top.machine.walk path l
  have ready := top.move fq hb kb
  rw [eb]
  exact ready.active.syntaxError Control.Repair.correction pending (by unfold budget at enough;omega)

end GWBasic.Proofs.Text.Dimension
