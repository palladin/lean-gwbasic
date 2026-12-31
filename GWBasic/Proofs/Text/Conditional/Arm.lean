import GWBasic.Proofs.Text.Conditional.Source
import GWBasic.Proofs.Text.Control.Step

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas encoded leading)
open Interactive.Entry.Flow (packed head size reference_none)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Fragment body)
open Record (unpack)
open Spec (Code)
open Kraken.AArch64 (MachineState)
open Control (Active SourceAt)
open Expression (Input)
open Control.Path (exec more)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec.Session (lift)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat} {xs ys : Code} {pc : Int64}
  {P : Invariant} {n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}

/-! An inline arm may start with a statement, a separator, or the end of the current record. -/

section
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

end

/-! A leading decimal reference transfers control. All other arms resume on the selected line. -/

verify_text L.selectedArm .. L.selectedArm_36

open Interactive.Entry.Test (Checks Case)

private def tests : List Case := [⟨.eq,0,textpc%L.endLine⟩,⟨.eq,58,textpc%L.skipSeparator⟩,
  ⟨.lt,48,textpc%L.nextStatement⟩,⟨.ge,58,textpc%L.nextStatement⟩]

private theorem choose : Checks exec .X1 textpc%L.selectedArm_32 textpc%L.selectedArm tests := by
  text_chain L.selectedArm to L.selectedArm_32

private theorem targetPC : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.selectedArm_32 (CPU.widen b) tests =
    if digit b then textpc%L.selectedArm_32 else Statement.After.next b := by decide +kernel

private theorem sameNumber {zs : Code} (eq : (Spec.lineNumber zs).map Prod.fst = some n) :
    ∃ rest, Spec.lineNumber zs = some (n,rest) := by
  cases h : Spec.lineNumber zs with
  | none => rw [h] at eq;contradiction
  | some pair =>
    rw [h,Option.map_some,Option.some.injEq] at eq
    exact ⟨pair.2,by rw [← eq]⟩

theorem takeArm (a : Input r xs) (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines textpc%L.selectedArm s m)
    (cur : Cursor stop (packed xs) s) (pending : Spec.Pending) (enough : 1600000 ≤ gas) :
    Matches (Related P) (lift env (Spec.takeArm .terminal (env.state w pending)
        ⟨loc,[],lines⟩ (unpack xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,t,u,lo,fr,last,atArm,path⟩ := Control.Path.test choose h cur
    (gas:=gas) (need:=1550000) (by change 1550000+8 ≤ gas;omega)
  rw [targetPC] at atArm
  rw [path,Spec.takeArm]
  have ref := Interactive.Entry.Flow.Conditional.number (unpack xs)
  by_cases d : digit (head xs)
  · rw [ite_eq_left d] at atArm
    have length : size xs ≤ stop := cur.size
    have := cur.fits
    obtain ⟨g,b,z,ys,n,left,fb,_,small,val,⟨tail,num,_⟩,_,live,run⟩ :=
      Control.Reference.call atArm.toLive a.toTail.toTokens last d (pc:=textpc%L.selectedArm_36)
        (textstep%L.selectedArm_32 _) (gas:=j) (need:=677101) (by omega)
    rw [num] at ref
    obtain ⟨rest,eq⟩ := sameNumber (n:=n) ref
    obtain ⟨k,rfl⟩ := splitGas g 1
    obtain ⟨v,jump,_,step⟩ := (atArm.keep fb live).advance (Frame.refl (rs:=[]))
      (textstep%L.selectedArm_36 _) k
    rw [eq,run,step]
    exact jump.jump val small pending [] (by omega)
  rw [reference_none a.toTail.toTokens.ascii (mt a.toTail.toTokens.digit_iff.mp d)] at ref
  have none : Spec.lineNumber (unpack xs) = none := by simpa using ref
  rw [ite_eq_right d] at atArm
  rw [none]
  exact inlineArm a (src.keep fr) atArm last pending (by omega)

end GWBasic.Proofs.Text.Conditional
