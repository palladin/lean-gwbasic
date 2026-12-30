import GWBasic.Proofs.Text.Frames.Return

/-! Induction on the BASIC stack handles any number of intervening FOR frames and the missing-caller diagnostic. -/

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

theorem unwind (h : Active w env shadow loc lines textpc%L.findSub s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s) (lo : 1024 ≤ stop - (packed xs).length)
    (stack : env.stack = fs) (pending : Spec.Pending) (body : Code)
    (budget : 3000010 + 18*fs.length ≤ gas) :
    Matches (Related P) (lift env (Spec.returnSub .terminal (env.state w pending)
      ⟨loc,body,lines⟩ (splitArgs (unpack xs)).1))
      (Console.cycle .terminal gas (.running none m)) := by
  induction fs generalizing env s m gas with
  | nil =>
    obtain ⟨j,rfl⟩ := splitGas gas 8
    obtain ⟨t,u,ha,path⟩ := find.empty h stack j
    rw [path,Spec.returnSub,show (env.state w pending).stack = [] from stack]
    exact returnWithoutGoSub.reportAt (d:=.returnWithoutGoSub) (env.state w pending)
      (.inl (by decide)) ha.toLive ha.atLocation env.bound ha.column (by omega)
  | cons f fs ih =>
    rw [List.length_cons] at budget
    obtain ⟨k,rfl⟩ := splitGas gas 18
    obtain ⟨t,u,ha,after,cell,pos,path⟩ := popSub h cur lo stack k
    rw [path,Spec.returnSub,show (env.state w pending).stack = f::fs from stack]
    cases f with
    | sub resume =>
      cases cell with
      | sub tag saved =>
        have bound := h.frames.fits
        rw [stack,List.length_cons] at bound
        unfold Spec.frameLimit at bound
        exact returning ha a after saved pos (by unfold base;omega) pending body (by omega)
    | loop counter =>
      have step := ih ha after rfl (gas:=k) (by omega)
      rw [Spec.returnSub] at step
      exact step


end GWBasic.Proofs.Text.Control.Stack
