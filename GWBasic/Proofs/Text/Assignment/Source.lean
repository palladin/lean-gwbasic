import GWBasic.Proofs.Text.Assignment.Restore
import GWBasic.Proofs.Text.Evaluation.Lookup

namespace GWBasic.Proofs.Text.Assignment

open Expression
open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineData MachineState)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment Cursor delimiter)
open Spec (Code Datum Symbol Binding NumericType)
open Spec.Session (perform lift)
open Control.Reference (keep)
open Evaluation
open Expression.Symbols

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat} {r : Fragment} {xs ys : Code}
  {P : Invariant} {last : Nat} {a n : Nat} {c : Char} {v : Datum} {pending : Spec.Pending}
  {k : Success} {b : UInt8} {raw : Code} {sym : Symbol} {ix : List Nat} {tail : Code} {pos : Nat}
  {ty : NumericType} {x : String}

/-! A successful expression must end at a BASIC delimiter before the destination is modified. -/

section
open Entry (compared)

variable {prior : Spec.Environment} {before : CPU.State} {prev : MachineData}

verify_text L.storeNamed_40 .. L.storeNamed_56

def accept (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code)
    (sym : Symbol) (ix : List Nat) : Success :=
  fun env st pair => match pair with
  | (v, []) => perform .terminal st loc env (Spec.Action.store w sym ix v) (continueAt loc lines tail)
  | _ => lift env (Spec.report .terminal st loc .syntaxError)

theorem check (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.storeNamed_40 s
      (if delimiter (head xs) then textpc%L.writeName else textpc%L.syntax) t := by
  have zero := Path.step (textstep%L.storeNamed_40 s)
  have test (b : UInt8) : (s.get .X1 == CPU.widen b) = true ↔ head xs = b := by
    rw [cur.head,beq_iff_eq];exact Entry.Scan.byte_eq
  have isZero : (s.get .X1 == 0) = true ↔ head xs = 0 := test 0
  by_cases z : head xs = 0
  · rw [ite_eq_left (show delimiter _ from Or.inl z)]
    rw [ite_eq_left (isZero.mpr z)] at zero
    exact ⟨_,Frame.refl,zero.extend (by decide)⟩
  rw [ite_eq_right (mt isZero.mp z)] at zero
  let c := compared s .X1 39
  have part := (zero.add (Path.step (textstep%L.storeNamed_44 s))).add (Path.step (textstep%L.storeNamed_48 c))
  have eq : c.equal = true ↔ head xs = 39 := test 39
  by_cases apostrophe : head xs = 39
  · rw [ite_eq_left (show delimiter _ from Or.inr (Or.inl apostrophe))]
    rw [ite_eq_left (eq.mpr apostrophe)] at part
    exact ⟨_,Frame.refl.cmp,part.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp apostrophe)] at part
  let t := compared c .X1 58
  have path := (part.add (Path.step (textstep%L.storeNamed_52 c))).add (Path.step (textstep%L.storeNamed_56 t))
  have last : t.equal = true ↔ head xs = 58 := test 58
  refine ⟨t,Frame.refl.cmp.cmp,?_⟩
  simp only [delimiter,z,apostrophe,false_or]
  by_cases colon : head xs = 58
  · rw [last.mpr colon,ite_eq_right (by decide : (!true) ≠ true)] at path
    rw [ite_eq_left colon];exact path
  · rw [Bool.eq_false_iff.mpr (mt last.mp colon),ite_eq_left (by decide : (!false) = true)] at path
    rw [ite_eq_right colon];exact path

theorem delivered (h : Top w env shadow r loc lines last textpc%L.storeNamed_32
    (savedTarget pos sym prior before prev) n xs textpc%L.storeNamed_32 s m)
    (place : Place prior sym ix pos) (val : ValueAt 0 n s m.data v) (enough : 2000415 ≤ gas) :
    Matches (Related P) (accept w loc lines (rest xs) sym ix env (env.state w pending) (v,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 7
  obtain ⟨a,b,ha,dest,ret,ptr,ty,ea⟩ := restore h place val (g+5)
  obtain ⟨t,fr,path⟩ := check ha.cursor
  obtain ⟨l,u,lo,last,k,eq⟩ := ha.machine.walk path g
  rw [ea,eq]
  have next := ha.move fr last k
  have iff : args xs = [] ↔ delimiter (head xs) := Control.Path.empty h.input.toTail.toTokens
  by_cases empty : args xs = []
  · rw [ite_eq_left (iff.mp empty)] at next
    rw [empty]
    exact store next dest empty (ret.keep fr k) ((fr.reg _ (by decide)).trans ptr)
      ((fr.reg _ (by decide)).trans ty) (by omega)
  · rw [ite_eq_right (mt iff.mpr empty)] at next
    cases rem : args xs with
    | nil => exact False.elim (empty rem)
    | cons => exact next.active.fail Control.Repair.correction .syntaxError pending (by omega)

end

/-! BASIC resolves the destination before testing the equals sign and evaluates the right-hand side before storing. -/

def rhs (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (sym : Symbol)
    (ix : List Nat) (xs : Code) (env : Spec.Environment) (st : Spec.State) :=
  match xs with
  | .char '=' :: raw => perform .terminal st loc env (Spec.Expression.read w raw) (accept w loc lines tail sym ix)
  | _ => lift env (Spec.report .terminal st loc .syntaxError)

/-- Both assignment and LINE INPUT resolve a target before validating what follows it. -/
abbrev Destination := Code → Symbol → List Nat → Code → Spec.Environment → Spec.State → Spec.Session.Transition

def resolveTarget (w : Spec.Workspace) (loc : Option Nat) (nextAt : Destination) (tail : Code) :
    Action.Done Target := fun env st data =>
  let next := nextAt tail data.1 data.2.1 data.2.2
  if (data.1.scalar data.2.1).isNone then
    perform .terminal st loc env (Spec.Action.resolve w data.1 data.2.1) (fun e t _ => next e t)
  else next env st

def resolved (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) :=
  resolveTarget w loc (rhs w loc lines) tail

theorem ignoreCell (x : Spec.Action (Binding × Nat)) : discard x = x >>= fun _ => pure PUnit.unit := rfl

theorem source :
    perform .terminal (env.state w pending) loc env (Spec.Session.assignment w xs) (continueAt loc lines tail) =
    perform .terminal (env.state w pending) loc env (Spec.Expression.target w xs) (resolved w loc lines tail) := by
  rw [Spec.Session.assignment,Action.bind]
  congr 1
  funext e st target
  obtain ⟨sym,ix,ys⟩ := target
  cases lookup : (sym.scalar ix).isNone <;>
    simp only [resolved,resolveTarget,ignoreCell,lookup,Bool.false_eq_true,ite_true,ite_false,Action.bind,Action.pure,rhs]
  case' true =>
    congr 1
    funext d u pair
  all_goals
    split
    · simp only [Action.bind]
      congr 1
      funext env t result
      obtain ⟨v,_|more⟩ := result <;> rfl
    · rename_i no
      split
      · exact False.elim (no _ rfl)
      · rfl

end GWBasic.Proofs.Text.Assignment
