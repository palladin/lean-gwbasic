import GWBasic.Proofs.Text.Screen.Evaluate

/-! Discharge the CLS-specific argument obligation. The only remaining
call is the shared expression evaluator at atom. -/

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

def run (w : Spec.Workspace) (env : Runtime) (loc : Option Nat)
    (lines : List Spec.Line) (pending : Spec.Pending) (xs : Code) :=
  Spec.Session.perform .terminal (env.state w pending) loc env
    (Spec.Text.cls w (splitArgs (unpack xs)).1)
    (resume loc lines (splitArgs (unpack xs)).2)

theorem explicit (a : Tokens xs) (pending : Spec.Pending)
    (arg : ¬delimiter (head xs)) (ne : head xs ≠ 44) :
    run w env loc lines pending xs =
    Spec.Session.perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w (splitArgs (unpack xs)).1)
      (result loc (resume loc lines (splitArgs (unpack xs)).2)) := by
  rw [run,argument]
  split
  · rename_i h; exact False.elim (arg ((Control.Path.empty a).mp h))
  · rename_i ys eq; exact False.elim (ne (comma_eq a eq))
  · rfl

theorem omitted (a : Tokens xs) (pending : Spec.Pending) :
    run w env loc lines pending (.char ',' :: xs) =
      cleared env.keyBar (finish w env.reset pending loc lines (spaces xs)) := by
  rw [run,argument]
  have first : (splitArgs (unpack (.char ',' :: xs))).1 =
      .char ',' :: (splitArgs (unpack xs)).1 := by
    change (splitArgs (.char ',' :: unpack xs)).1 = _
    rw [Interactive.Entry.Flow.split_cons _ (by decide) (by decide) (by decide)]
  have clear := comma_apply (loc := loc) (lines := lines) (w := w) (env := env) 0 a pending
  rw [redraw_eq,ite_eq_right (by decide : ¬(0:Nat) = 1)] at clear
  rw [first] at clear ⊢
  exact clear

theorem comma (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r (.char ',' :: xs)) (aligned : Aligned (.char ',' :: xs)) (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clsArgument_32 s m)
    (cur : Cursor last (44 :: packed xs) s) (pending : Spec.Pending) (enough : 131499998 ≤ gas) :
    Matches (Related P) (run w env loc lines pending (.char ',' :: xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,le,h,fr,c,same⟩ :=
    consume (dst := textpc%L.clsArgument_36) a cur tail.toTokens.tail
      (textstep%L.clsArgument_32 s) (gas := gas) (need := 2000033) (by omega)
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨b,page,next⟩ := step h .refl (textstep%L.clsArgument_36 t) k
  rw [omitted tail.toTokens.tail,same,next]
  exact clear repair ok (comma_tail tail) (aligned.punct (by decide)).spaces (src.keep fr) page c pending (by omega)

theorem value (repair : Correction P) (read : Expression.Read P) : Value P := by
  intro w env shadow s m last xs gas cmd first arg src a cur scratch budget
  have input := Expression.keyword cmd.ok first
  have h := input.toTail.toTokens
  have valid := Tail.start cmd.ok
  rw [first] at valid
  have selected : evaluate cmd (splitArgs (unpack xs)).1 (splitArgs (unpack xs)).2 =
      run w env cmd.loc cmd.following cmd.pending (spaces xs) := by
    rw [run,←valid.toTokens.tail.source,split_spaces]
    rfl
  rw [selected]
  obtain ⟨g,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,fr,last',upper,same⟩ := choose a cur g
  rw [same]
  unfold targetPC at last'
  by_cases eq : head (spaces xs) = 44
  · rw [ite_eq_left eq] at last'
    obtain ⟨ys,e⟩ := Control.Path.symbol h eq
    change spaces xs = .char ',' :: ys at e
    rw [e] at input cur ⊢
    exact comma repair cmd.ok input.toTail input.aligned (src.keep fr) last' (cur.keep fr) cmd.pending (by omega)
  · rw [ite_eq_right eq] at last'
    rw [explicit h cmd.pending arg eq]
    exact read (dst := textpc%L.clsValue_4) cmd.pending _ cmd.ok input (src.keep fr) last'
      (cur.keep fr) ((upper.memory _ _ (by decide) (by decide)).trans scratch)
      (textstep%L.clsValue t) (by decide +kernel) (by omega)
      (continuation repair cmd.ok _ _)

end GWBasic.Proofs.Text.Screen.Cls
