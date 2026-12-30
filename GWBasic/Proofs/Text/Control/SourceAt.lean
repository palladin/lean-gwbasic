import GWBasic.Proofs.Text.Control.Advance
import GWBasic.Proofs.Text.Control.Origin

/-! A direct line lives in the token buffer. A stored line lives at
a record in the program table. In both cases the continuation starts
at the same unconsumed delimiter in the original line. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame Context located)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (Shape packed head splitArgs)
open Statement (Fragment normalized handler Cursor Rest delimiter)
open Record (unpack)
open Spec (Code Token spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas last : Nat}
  {r : Fragment} {xs ys : Code} {pc dst : Int64} {P : Invariant}

inductive SourceAt (w shadow : Spec.Workspace) (r : Fragment) (s : CPU.State) :
    Option Nat → List Spec.Line → Nat → Prop where
  | direct (buffer : bytesAt s 61440 (Statement.code r.origin ++ [0])) :
      SourceAt w shadow r s none [] r.stop
  | stored {pre post} (position : Position w shadow pre (r.origin::post))
      (base : s.get .X10 = .ofNat 64 (address pre))
      (mode : s.get .X24 = 1) (number : s.get .X12 = .ofNat 64 r.origin.number) :
      SourceAt w shadow r s (some r.origin.number) (post.map Row.source) (stop pre r.origin)

theorem SourceAt.keep {rs : List XReg} (src : SourceAt w shadow r s loc lines last)
    (fr : Frame s t rs) (base : XReg.X10 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide) :
    SourceAt w shadow r t loc lines last := by
  cases src with
  | direct b => exact .direct (b.same fr.mem)
  | stored p b m n =>
    exact .stored p ((fr.reg _ base).trans b) ((fr.reg _ mode).trans m) ((fr.reg _ number).trans n)

theorem SourceAt.resume (src : SourceAt w shadow r s loc lines last)
    (ok : CodeOK r.encoded.body) (rest : Rest r xs ys)
    (active : Active w env shadow loc lines textpc%L.afterStatement s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 1400000 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.advance .terminal (env.state w pending) ⟨loc,ys,lines⟩))
      (Console.cycle .terminal gas (.running none m)) := by
  have fit := cur.fits
  have le : (xs.flatMap tokenBytes).length ≤ last := cur.size
  cases src with
  | direct buf =>
    exact rest.run ok pending active.saved active.context buf active.here cur (by omega)
  | stored p b mode n =>
    exact afterStatement rest ok active.toLive p b mode n active.column active.frames cur pending (by omega)

end GWBasic.Proofs.Text.Control
