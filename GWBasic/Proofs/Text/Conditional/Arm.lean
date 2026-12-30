import GWBasic.Proofs.Text.Conditional.Inline
import GWBasic.Proofs.Text.Control.Step

/-! A leading decimal reference transfers control. All other arms resume on the selected line. -/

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
