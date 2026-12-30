import GWBasic.Proofs.Text.Frames.Restore
import GWBasic.Proofs.Text.Listing.Correction

/-! A RETURN with a destination reuses the line-number and GOTO routines after removing the saved call. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Interactive.Entry.Flow.Stack.Extended
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}

open Spec.Session (lift)
open Interactive.Entry.Flow (reference_none)

def jumpTo (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (body xs : Code) :=
  match Spec.lineNumber xs with
  | none => lift env (Spec.report .terminal (env.state w pending) loc .syntaxError)
  | some (n,_) => lift env (Spec.jump .terminal (env.state w pending) ⟨loc,body,lines⟩ n)

theorem destination (h : Active w env shadow loc lines textpc%L.gotoArgument s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (body : Code) (budget : 3000000 ≤ gas) :
    Matches (Related P) (jumpTo w env pending loc lines body (splitArgs (unpack xs)).1)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 4
  obtain ⟨g,t,le,fr,path⟩ := GoTo.check.runSegment s k
  rw [cur.head,GoTo.targetPC] at path
  have cut : GoTo.region.cut (if digit (head xs) then textpc%L.gotoArgument_16
      else textpc%L.syntax) = true := by split <;> decide +kernel
  obtain ⟨u,rep,high,_,eq⟩ := Block.reaches h.here.rep (path.trans (Block.exit cut g t))
  have atArg := h.keep fr (h.move fr rep high)
  rw [show GoTo.tests.length * 2 = 4 from rfl] at eq
  rw [eq,jumpTo]
  by_cases d : digit (head xs)
  · rw [ite_eq_left d] at atArg
    have sizeBound : size xs ≤ stop := cur.size
    have := cur.fits
    obtain ⟨j,b,v,ys,n,lo,frame,_,small,value,⟨tail,num,_⟩,_,found,run⟩ :=
      Reference.call atArg.toLive a (cur.keep fr) d (pc:=textpc%L.seekLine)
        (textstep%GoTo.L.gotoArgument_16 _) (gas:=g) (need:=677100) (by omega)
    rw [num,run]
    exact (atArg.keep frame found).jump value small pending body lo
  · rw [ite_eq_right d] at atArg
    rw [reference_none a.ascii (mt a.digit_iff.mp d)]
    exact atArg.syntaxError Repair.correction pending (by omega)


end GWBasic.Proofs.Text.Control.Stack
