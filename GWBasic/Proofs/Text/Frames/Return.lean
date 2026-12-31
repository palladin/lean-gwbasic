import GWBasic.Proofs.Text.Frames.Restore
import GWBasic.Proofs.Text.Listing.Correction
import GWBasic.Proofs.Text.Frames.Pop
import GWBasic.Proofs.Text.Control.Underflow

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (splitGas)
open Interactive.Entry.Flow (packed head size splitArgs)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Fragment body delimiter)
open Record (unpack)
open Spec (Code)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat} {xs ys : Code} {pc dst : Int64}
  {P : Invariant}

/-! A RETURN with a destination reuses the line-number and GOTO routines after removing the saved call. -/

section
open Interactive.Entry.Flow.Stack.Extended
open Spec.Session (lift)
open Interactive.Entry.Flow (reference_none)

variable {j n a : Nat} {b : UInt8} {v : CPU.State} {pending : Spec.Pending}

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

end

/-! RETURN without an argument restores the exact source position. A line argument transfers control from the current site instead. -/

open Path
open Spec.Session (lift)
open Interactive.Entry.Test (Checks)

variable {i j n a : Nat} {b : UInt8} {rs : List XReg} {p : Spec.Cursor} {r : Fragment}
  {v : CPU.State} {pending : Spec.Pending} {row : Nat}

verify_text L.findSub_32 .. L.resumeFrame_4

def boundary : List Interactive.Entry.Test.Case :=
  [⟨.eq,0,textpc%L.resumeFrame⟩,⟨.eq,39,textpc%L.resumeFrame⟩,⟨.eq,58,textpc%L.resumeFrame⟩]

theorem test : Checks Path.exec .X1 textpc%L.findSub_56 textpc%L.findSub_32 boundary := by
  text_chain L.findSub_32 to L.findSub_56

theorem decision : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.findSub_56 (CPU.widen b) boundary =
    if delimiter b then textpc%L.resumeFrame else textpc%L.findSub_56 := by decide +kernel

theorem resumeSaved (h : Active w env shadow loc lines textpc%L.resumeFrame s m)
    (saved : Frames.Saved w shadow p s i) (ptr : s.get .X8 = .ofNat 64 i) (fit : i+7 < 65536)
    (pending : Spec.Pending) (budget : 1400031 ≤ gas) :
    Matches (Related P) (lift env (Spec.advance .terminal (env.state w pending) p))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 30
  obtain ⟨g,r,xs,last,t,u,le,ok,rest,src,ha,cur,_,eq⟩ :=
    restore h.toLive h.frames h.column saved ptr fit (dst:=textpc%L.resumeFrame_4)
      (textstep%L.resumeFrame s) j
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨v,hv,run⟩ := Path.reach ha (rs:=[]) .refl (Path.more (textstep%L.resumeFrame_4 t) (gas:=0)) k
  rw [eq,run]
  exact src.resume ok rest hv cur pending (by omega)

theorem returning (h : Active w env shadow loc lines textpc%L.findSub_32 s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s) (saved : Frames.Saved w shadow p s i)
    (ptr : s.get .X8 = .ofNat 64 i) (fit : i+7 < 65536)
    (pending : Spec.Pending) (body : Code) (budget : 3000007 ≤ gas) :
    Matches (Related P) (lift env
      (if (splitArgs (unpack xs)).1.isEmpty then Spec.advance .terminal (env.state w pending) p else
        match Spec.lineNumber (splitArgs (unpack xs)).1 with
        | some (n,_) => Spec.jump .terminal (env.state w pending) ⟨loc,body,lines⟩ n
        | none => Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,le,fr,next,ha,eq⟩ := Path.test test h cur (gas:=gas) (need:=3000001) budget
  rw [decision] at ha
  rw [eq]
  simp only [List.isEmpty_iff]
  by_cases empty : delimiter (head xs)
  · rw [ite_eq_left empty] at ha
    rw [ite_eq_left ((Path.empty a).mpr empty)]
    have keep : Frames.Keep s t (i+24) := fun buf _ => buf.same fr.mem
    obtain ⟨r,zs,last,row,ok,rest,site,bytes⟩ := saved
    exact resumeSaved ha ⟨r,zs,last,row,ok,rest,keep.site site,bytes.same fr.mem⟩
      ((fr.reg _ (by decide)).trans ptr) fit pending (by omega)
  · rw [ite_eq_right empty] at ha
    rw [ite_eq_right (mt (Path.empty a).mp empty)]
    obtain ⟨k,rfl⟩ := splitGas g 1
    obtain ⟨v,hv,run⟩ := Path.reach ha (rs:=[]) .refl (Path.more (textstep%L.findSub_56 t) (gas:=0)) k
    rw [run]
    have result := destination (P:=P) (gas:=k) hv a next pending body (by omega)
    unfold jumpTo at result
    cases line : Spec.lineNumber (splitArgs (unpack xs)).1 <;> rw [line] at result <;> exact result

end GWBasic.Proofs.Text.Control.Stack
