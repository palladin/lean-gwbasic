import GWBasic.Proofs.Text.Assignment.Restore

/-! A successful expression must end at a BASIC delimiter before the destination is modified. -/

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

open Calls (frame Space Slot SavedSlots)
open ImageIndex (opcode)
variable {prior : Spec.Environment} {before : CPU.State} {prev : MachineData}


open Entry (compared)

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

end GWBasic.Proofs.Text.Assignment
