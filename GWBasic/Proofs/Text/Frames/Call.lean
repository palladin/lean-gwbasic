import GWBasic.Proofs.Text.Frames.Suffix
import GWBasic.Proofs.Text.Frames.Push
import GWBasic.Proofs.Text.Listing.Correction
import GWBasic.Proofs.Text.Control.Failure

/-! GOSUB first locates the saved continuation, then checks frame capacity and takes the ordinary jump. -/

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
open Spec.Parser (returnPoint)

theorem subCall (h : Active w env shadow loc lines textpc%L.subSuffix s m)
    (ok : CodeOK r.encoded.body) (src : SourceAt w shadow r s loc lines stop)
    (input : Expression.Input r xs) (cur : Cursor stop (packed ys) s)
    (cross : Reference.Skipped xs ys) (small : n ≤ 65529) (val : s.get .X17 = .ofNat 64 n)
    (pending : Spec.Pending) (lo : 4000000 ≤ gas) :
    let next : Spec.Cursor := ⟨loc,returnPoint false false (unpack xs),lines⟩
    Matches (Related P) (lift env (if env.stack.length ≥ Spec.frameLimit then
      Spec.report .terminal (env.state w pending) loc .memory else
      Spec.jump .terminal {(env.state w pending) with stack:=.sub next::env.stack} next n))
      (Console.cycle .terminal gas (.running none m)) := by
  dsimp only
  obtain ⟨ready,eq⟩ := crossed cross (.start input.aligned)
  have length : ys.length ≤ stop := Nat.le_trans (Statement.Data.tokens_le ys) cur.size
  have := cur.fits
  obtain ⟨j,t,u,zs,left,last,ft,next,rest,path⟩ := suffix h
    (input.toTail.toTokens.sub cross.suffix.subset) (cross.suffix.trans input.suffix) ready cur
    (gas:=gas) (need:=2000050) (by omega)
  obtain ⟨k,rfl⟩ := splitGas j 8
  obtain ⟨g,b,z,le,fb,check,ptr,_,run⟩ := available last (dst:=textpc%L.saveSub_4) (textstep%L.saveSub _) k
  rw [path,run,eq]
  by_cases full : env.stack.length ≥ Spec.frameLimit
  · rw [ite_eq_left full] at check ⊢
    exact check.fail Repair.correction .memory pending (by omega)
  rw [ite_eq_right full] at check ⊢
  obtain ⟨l,rfl⟩ := splitGas g 36
  have room := Nat.lt_of_not_ge full
  obtain ⟨i,c,v,enough,jump,keep,save⟩ := pushSub check ok ((src.keep ft).keep fb)
    (Reference.keep next fb) rest (ptr room) room l
  rw [save]
  exact jump.jump (keep.trans ((fb.reg _ (by decide)).trans ((ft.reg _ (by decide)).trans val)))
    small pending _ (by omega)

end GWBasic.Proofs.Text.Control.Stack
