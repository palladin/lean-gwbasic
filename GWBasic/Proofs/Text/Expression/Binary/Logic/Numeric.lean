import GWBasic.Proofs.Text.Expression.Binary.Logic.Mixed

/-! Two numeric operands share the integer-division conversion path. Only the final arithmetic depends on the operator tag. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}

namespace Logic

open Interactive.Entry.Packed (Holds signWord width)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)
variable {l r' : Int16} {isAnd : Bool} {v z : Word}

open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (convertInt convertBoth)


theorem operatorByte (isAnd : Bool) :
    byte (operation isAnd) = 238 ∨ byte (operation isAnd) = 239 := by
  cases isAnd <;> decide

theorem numeric (repair : Correction P) (isAnd : Bool) (x y : Value) :
    Operation P textpc%L.intDivide 31874 (operation isAnd) (.num x) (.num y) := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs op _ enough cont
  cases lhs.result with
  | num left =>
    cases rhs with
    | num right =>
      obtain ⟨i,rfl⟩ := splitGas gas 740
      obtain ⟨g,t,le,ft,out⟩ := convertBoth left right op i
      rcases out with ⟨bad,path⟩ | ⟨l,r',ok,good,mag,sg,val,tag,path⟩
      · obtain ⟨u,hu,ku,same⟩ := scanned h.machine path
        have err := (h.move ft hu ku).active.fail repair .overflow pending
          (by unfold budget at enough;omega : 2000000 ≤ g)
        rw [same]
        rcases bad with bad | ⟨l,ok,bad⟩
        · rw [leftError bad];exact err
        · rw [rightError ok bad];exact err
      · obtain ⟨j,rfl⟩ := splitGas g 4
        obtain ⟨f,c,low,fc,step⟩ := Interactive.Entry.Scan.Extended.Arithmetic.IntDivision.logicalPath
          tag (operatorByte isAnd) j
        obtain ⟨z,rfl⟩ := splitGas f 16
        obtain ⟨b,hb,kb,same⟩ := scanned h.machine (path.trans step)
        have am : (c.get .X16).toNat = l.toInt.natAbs := by rw [fc.reg _ (by decide),mag]
        obtain ⟨q,d,u,pay,fd,hu,ans,ku,eq⟩ := execute hb am ((fc.reg _ (by decide)).trans sg)
          (val.frame fc) ((fc.reg _ (by decide)).trans tag) z
        rw [same,eq,success ok good]
        have top := h.move (ft.trans (fc.weaken (by decide))) hb kb
        exact cont (top.move fd hu ku) ⟨.num ans,fun _ => nofun⟩ (by omega)

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
