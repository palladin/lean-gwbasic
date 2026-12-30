import GWBasic.Proofs.Text.Conditional.Source

/-! An inline arm may start with a statement, a separator, or the end of the current record. -/

namespace GWBasic.Proofs.Text.Conditional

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

open Control (Active Live SourceAt Tail Tokens)
open Expression (Input)
open Control.Path (exec more)
open Statement (Rest)
variable {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec (Token Keyword Value)
open Screen (Aligned)
open Interactive.Entry.Flow (space_free reference_none)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
variable {value : Value} {key : Keyword}

open Statement (skip free)
open Statement.After (done next)

def fragment (h : Input r xs) : Fragment :=
  ⟨r.origin,⟨r.source.number,skipSeparators (unpack xs),none⟩,
    ⟨r.encoded.number,skipSeparators xs,none⟩,
    List.IsSuffix.trans (List.dropWhile_suffix _) (h.suffix.trans r.suffix),
    (Statement.skip_source h.ok).symm,h.shape.separators,h.aligned.skip⟩

theorem inlineArm (a : Input r xs) (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines (next (head xs)) s m)
    (cur : Cursor stop (packed xs) s) (pending : Spec.Pending) (enough : 1400000 ≤ gas) :
    Matches (Related P) (lift env (Spec.advance .terminal (env.state w pending)
        ⟨loc,skipSeparators (unpack xs),lines⟩))
      (Console.cycle .terminal gas (.running none m)) := by
  have bound := cur.size
  have := cur.fits
  obtain ⟨j,t,lo,fr,atEnd,path⟩ := Statement.After.loop cur (noSpace a) (gas:=gas)
    (need:=740000) (by omega)
  have cut : Statement.After.region.cut (done ((skip (packed xs)).headD 0)) = true := by
    unfold done;split <;> decide +kernel
  obtain ⟨u,actual,upper,_,same⟩ := Block.reaches h.here.rep (path.trans (Block.exit cut j t))
  have raw : skip (packed xs) = (fragment a).bytes := Statement.skip_raw a.ok
  have first := free (packed xs)
  rw [raw] at atEnd actual first
  have final := h.keep fr (h.toLive.move fr actual upper)
  have legal : CodeOK (fragment a).encoded.body := a.ok.sub (List.dropWhile_subset _)
  rw [same]
  cases src.keep fr with
  | direct buf =>
    have place : Statement.Place w env shadow (fragment a) (done ((fragment a).bytes.headD 0)) t u :=
      ⟨final.saved,final.context,final.here,buf,legal,atEnd,first⟩
    exact place.advance pending (by omega)
  | stored pos base mode num =>
    exact Control.advance (row:=fragment a) final.toLive pos base mode num final.column final.frames
      legal atEnd first pending lo

end GWBasic.Proofs.Text.Conditional
