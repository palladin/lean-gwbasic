import GWBasic.Proofs.Text.Screen.Argument
import GWBasic.Proofs.Text.Screen.Clear
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Text.Screen.Separator
import GWBasic.Proofs.Text.Screen.KeySteps
import GWBasic.Proofs.Text.Listing.Read
import GWBasic.Proofs.Text.Control.Failure

namespace GWBasic.Proofs.Text.Screen.Cls

open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt Correction)
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head splitArgs split_spaces)
open Statement (Fragment body Cursor delimiter)
open Spec (Code spaces)
open Record (unpack)
open Interactive.Entry.Store.Extended (CodeOK)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat}

/-! Synchronize the page operation and the trailing syntax check.
A bad argument after the optional comma can be diagnosed after the
screen has already been cleared. -/

section
open Interactive.Entry (compared compared_eq)

verify_text L.clsApply .. L.clsApply_4

def resume (loc : Option Nat) (lines : List Spec.Line) (ys : Code) : Action.Done Unit :=
  fun e st _ => Spec.Session.lift e (Spec.advance .terminal st ⟨loc,ys,lines⟩)

def finish (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  Spec.Session.lift env
    (if (splitArgs (unpack xs)).1 = [] then
       Spec.advance .terminal (env.state w pending) ⟨loc,(splitArgs (unpack xs)).2,lines⟩
     else Spec.report .terminal (env.state w pending) loc .syntaxError)

theorem redraw_eq (pending : Spec.Pending) (mode : Nat) :
    redraw loc (resume loc lines (splitArgs (unpack xs)).2) env (env.state w pending)
      mode (splitArgs (unpack xs)).1 =
    if mode = 1 then finish w env pending loc lines xs
    else cleared env.keyBar (finish w env.reset pending loc lines xs) := by
  unfold redraw finish
  simp only [beq_iff_eq,List.isEmpty_iff]
  rcases env with ⟨⟨_,_,_,_,_,bar⟩,_,_,_⟩
  cases bar <;> by_cases endArgs : (splitArgs (unpack xs)).1 = [] <;>
    by_cases one : mode = 1 <;> simp only [one,endArgs,ite_true,ite_false] <;> rfl

theorem clear (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : Aligned xs) (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clearText s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2000032 ≤ gas) :
    Matches (Related P) (cleared env.keyBar (finish w env.reset pending loc lines xs))
      (Console.cycle .terminal gas (.running none m)) := by
  have costLe : cost env.keyBar ≤ 22 := by cases env.keyBar <;> decide
  obtain ⟨k,rfl⟩ := splitGas gas (cost env.keyBar + 4)
  obtain ⟨v,atPage,first⟩ := step a .refl (textstep%L.clearText s) (k+cost env.keyBar+3)
  obtain ⟨t,u,fr,last,same⟩ := page atPage k
  rw [←Nat.add_assoc,first,same]
  exact eraseMatches _ (Control.completeStatement repair ok tail (fun _ => aligned) (src.keep fr) last
    (Control.Reference.keep cur fr) pending (by omega))

theorem apply (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : Aligned xs) (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clsApply s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2000034 ≤ gas)
    {mode : Nat} (value : (s.get .X17).toNat = mode) :
    Matches (Related P) (redraw loc (resume loc lines (splitArgs (unpack xs)).2)
      env (env.state w pending) mode (splitArgs (unpack xs)).1)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 2
  let t := compared s .X17 1
  have fr : Frame s t [] := Frame.refl.cmp
  have eq : t.equal = true ↔ mode = 1 := by
    unfold t
    rw [compared_eq,beq_iff_eq,←BitVec.toNat_inj,value]
    rfl
  have path : Control.Path.exec 2 textpc%L.clsApply s =
      Control.Path.exec 0 (if mode = 1 then textpc%L.afterStatement else textpc%L.clearText) t := by
    rw [Control.Path.more (textstep%L.clsApply _),Control.Path.more (textstep%L.clsApply_4 _)]
    by_cases one : mode = 1
    · rw [ite_eq_left (eq.mpr one),ite_eq_left one]
    · rw [ite_eq_right (mt eq.mp one),ite_eq_right one]
  obtain ⟨u,last,same⟩ := Control.Path.reach a fr path g
  rw [redraw_eq,same]
  split at last <;> rename_i h
  · rw [ite_eq_left h]
    exact Control.completeStatement repair ok tail (fun _ => aligned) (src.keep fr) last (cur.keep fr) pending (by omega)
  · rw [ite_eq_right h]
    exact clear repair ok tail aligned (src.keep fr) last (cur.keep fr) pending (by omega)

end

/-! A valid numeric CLS mode accepts a delimiter or a single comma.
An invalid separator is reported before changing the display. -/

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
