import GWBasic.Proofs.Text.Screen.Argument
import GWBasic.Proofs.Text.Screen.Clear

/-! Synchronize the page operation and the trailing syntax check.
A bad argument after the optional comma can be diagnosed after the
screen has already been cleared. -/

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

end GWBasic.Proofs.Text.Screen.Cls
