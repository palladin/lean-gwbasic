import GWBasic.Proofs.Text.Screen.Apply
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Text.Screen.Separator
import GWBasic.Proofs.Text.Screen.KeySteps
import GWBasic.Proofs.Text.Listing.Read
import GWBasic.Proofs.Text.Control.Failure

/-! A valid numeric CLS mode accepts a delimiter or a single comma.
An invalid separator is reported before changing the display. -/

namespace GWBasic.Proofs.Text.Screen.Cls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (split_cons)

theorem comma_apply (mode : Nat) (a : Tokens xs) (pending : Spec.Pending) :
    applyMode loc (resume loc lines (splitArgs (unpack (.char ',' :: xs))).2)
      env (env.state w pending) mode (splitArgs (unpack (.char ',' :: xs))).1 =
    redraw loc (resume loc lines (splitArgs (unpack (spaces xs))).2)
      env (env.state w pending) mode (splitArgs (unpack (spaces xs))).1 := by
  change applyMode loc (resume loc lines (splitArgs (.char ',' :: unpack xs)).2) env
    (env.state w pending) mode (splitArgs (.char ',' :: unpack xs)).1 = _
  rw [split_cons _ (by decide) (by decide) (by decide),←a.source,split_spaces]
  rfl

theorem bad_separator (mode : Nat) (a : Tokens xs) (pending : Spec.Pending)
    (arg : ¬delimiter (head xs)) (ne : head xs ≠ 44) :
    applyMode loc (resume loc lines ys) env (env.state w pending) mode (splitArgs (unpack xs)).1 =
    rejected env (env.state w pending) loc .illegal := by
  have empty := mt (Control.Path.empty a).mp arg
  rw [applyMode]
  · exact empty
  · intro l eq;exact ne (comma_eq a eq)

open Separator in
theorem afterMode (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : Aligned xs) (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clsMode_28 s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2327723 ≤ gas)
    {mode : Nat} (value : (s.get .X17).toNat = mode) :
    Matches (Related P) (applyMode loc (resume loc lines (splitArgs (unpack xs)).2)
      env (env.state w pending) mode (splitArgs (unpack xs)).1)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,le,fr,active,path⟩ :=
    Separator.path a cur (gas := gas) (need := 2327716) enough
  rw [path]
  have v : (t.get .X17).toNat = mode := by rw [fr.reg _ (by decide),value]
  unfold Separator.dest at active
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at active
    have result := apply repair ok tail aligned (src.keep fr) active (cur.keep fr) pending
      (gas := g) (by omega) v
    rw [(Control.Path.empty tail.toTokens).mpr done] at result ⊢
    exact result
  rw [ite_eq_right done] at active
  by_cases comma : head xs = 44
  · rw [ite_eq_left comma] at active
    obtain ⟨ys,eq⟩ := Control.Path.symbol tail.toTokens comma
    change xs = .char ',' :: ys at eq
    subst xs
    change Cursor last (44 :: packed ys) s at cur
    rw [comma_apply mode tail.toTokens.tail]
    obtain ⟨g',v',u',le',h,f,c,same⟩ := consume (dst := textpc%L.clsApply) active
      (cur.keep fr) tail.toTokens.tail (textstep%L.clsMode_56 t) (gas := g) (need := 2000034) le
    rw [same]
    exact apply repair ok (comma_tail tail) (aligned.punct (by decide)).spaces ((src.keep fr).keep f) h c pending le'
      (by rw [f.reg _ (by decide),v])
  · rw [ite_eq_right comma] at active
    rw [bad_separator mode tail.toTokens pending done comma]
    exact Control.Active.fail repair .illegal active pending (by omega)

end GWBasic.Proofs.Text.Screen.Cls
