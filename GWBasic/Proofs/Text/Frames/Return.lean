import GWBasic.Proofs.Text.Frames.Destination
import GWBasic.Proofs.Text.Frames.Pop
import GWBasic.Proofs.Text.Control.Underflow

/-! RETURN without an argument restores the exact source position. A line argument transfers control from the current site instead. -/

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
open Path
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
open Interactive.Entry.Test (Checks)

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
