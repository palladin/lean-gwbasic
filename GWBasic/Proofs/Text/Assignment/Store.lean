import GWBasic.Proofs.Text.Assignment.String
import GWBasic.Proofs.Text.Assignment.Convert
import GWBasic.Proofs.Text.Expression.Binary.Types

/-! The two type-tag checks precede conversion or string copying. Mixed assignments report a type mismatch. -/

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


open Entry (compared)

verify_text L.writeName .. L.writeName_16
verify_text L.storeString .. L.storeString_4

def storePC (kind : Option NumericType) (v : Datum) : Int64 :=
  if kind.isNone then
    if !Binary.isString v then textpc%L.typeMismatch else textpc%L.storeString_8
  else
    if Binary.isString v then textpc%L.typeMismatch else textpc%L.assignConvert

theorem route (val : Expression.Returned s d v) (width : s.get .X8 = tag sym.kind) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.writeName s (storePC sym.kind v) t := by
  let c := compared s .X8 1
  let t := compared c .X15 1
  have x : c.equal = sym.kind.isNone := by
    change (s.get .X8 == 1) = _
    rw [width]
    cases sym.kind with
    | none => rfl
    | some k => cases k <;> rfl
  have y : t.equal = Binary.isString v := Binary.leftTag (s:=s) val
  have first := (Path.step (textstep%L.writeName s)).add
    (Path.step (textstep%L.writeName_4 c))
  refine ⟨t,Frame.refl.cmp.cmp,?_⟩
  rw [x] at first
  rw [storePC]
  split
  · rename_i string
    rw [ite_eq_left string] at first
    have path := (first.add (Path.step (textstep%L.storeString c))).add (Path.step (textstep%L.storeString_4 t))
    rw [y] at path
    exact path.extend (by decide)
  · rename_i num
    rw [ite_eq_right num] at first
    have path := (first.add (Path.step (textstep%L.writeName_8 c))).add (Path.step (textstep%L.writeName_12 t))
    rw [y] at path
    split
    · rename_i isStr
      rw [ite_eq_left isStr] at path
      exact path.extend (by decide)
    · rename_i isNum
      rw [ite_eq_right isNum] at path
      exact path.add (Path.step (textstep%L.writeName_16 t))

theorem store (h : Focus w env shadow r loc lines last n xs textpc%L.writeName s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (val : Expression.Returned s m.data v)
    (addr : s.get .X2 = .ofNat 64 pos) (width : s.get .X8 = tag sym.kind) (enough : 2000408 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.store w sym ix v) (continueAt loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 5
  obtain ⟨t,fr,path⟩ := route val width
  obtain ⟨l,u,lo,last,kept,eq⟩ := h.machine.walk path g
  rw [eq]
  have next := h.move fr last kept
  have ptr := (fr.reg .X2 (by decide)).trans addr
  have wtag := (fr.reg .X8 (by decide)).trans width
  cases kind : sym.kind with
  | none =>
    rw [kind] at next
    cases val.keep fr kept with
    | str tag slot => exact string next place endAt kind tag slot ptr (by omega)
    | num held =>
      rw [storeEq,Action.bind,Symbol.coerce,kind]
      exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | some k =>
    rw [kind] at next wtag
    cases val.keep fr kept with
    | num held => exact convert next place endAt kind held ptr wtag (by omega)
    | str tag slot =>
      rw [storeEq,Action.bind,Symbol.coerce,kind]
      exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)

end GWBasic.Proofs.Text.Assignment
