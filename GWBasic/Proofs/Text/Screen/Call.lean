import GWBasic.Proofs.Text.Screen.AfterMode
import GWBasic.Proofs.Text.Screen.Range
import GWBasic.Proofs.Text.Control.Convert
import GWBasic.Proofs.Text.Screen.Cls
import GWBasic.Proofs.Text.Expression.Call

namespace GWBasic.Proofs.Text.Screen.Cls

open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head splitArgs split_spaces)
open Statement (Fragment body Cursor delimiter)
open Spec (Code spaces)
open Record (unpack)
open Interactive.Entry.Store.Extended (CodeOK)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat}

/-! Synchronize conversion, overflow, the sign and range tests, and
the optional trailing comma of an evaluated CLS argument. -/

section
open Interactive.Entry.Packed (Holds)

verify_text L.clsMode .. L.clsMode

theorem mode (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : Aligned xs) (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clsMode_12 s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2327727 ≤ gas)
    {z : Int16} (value : Holds s (.integer z)) :
    Matches (Related P) (checked loc (resume loc lines (splitArgs (unpack xs)).2)
      env (env.state w pending) (splitArgs (unpack xs)).1 z)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,t,le,fr,path⟩ := Range.steps value
  obtain ⟨g,rfl⟩ := splitGas gas k
  obtain ⟨u,last,same⟩ := Control.Path.reach a fr path g
  rw [same,checked]
  unfold Range.destination at last
  split at last <;> rename_i sign
  · rw [ite_eq_left sign]
    exact afterMode repair ok tail aligned (src.keep fr) last (cur.keep fr) pending (by omega)
      (by rw [fr.reg _ (by decide),value.2.2];omega)
  · rw [ite_eq_right sign]
    exact Control.Active.fail repair .illegal last pending (by omega)

theorem converted (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : Aligned xs) (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clsMode s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2328092 ≤ gas)
    {v : Spec.Value} (value : Holds s v) :
    Matches (Related P) (integer loc (resume loc lines (splitArgs (unpack xs)).2)
      env (env.state w pending) (splitArgs (unpack xs)).1 v)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ : ∃ j, gas = j+364+1 := ⟨gas-365,by omega⟩
  have fr : Frame s (s.put .X8 2) [.X8] := Frame.refl.put (by decide)
  obtain ⟨b,call,first⟩ := Control.Path.reach a fr
    (Control.Path.more (gas := 0) (textstep%L.clsMode s)) (j+364)
  obtain ⟨g,t,u,le,ft,last,out,same⟩ := call.convert Interactive.Entry.Scan.Extended.Conversion.cls (by decide +kernel)
    (value.frame fr) (kind := .integer) (by rw [get_put,ite_eq_left rfl];rfl) j
  rw [first,same,integer]
  unfold Spec.Value.coerceTo at out last
  cases eq : v.convert .integer with
  | none =>
    rw [eq] at last
    exact Control.Active.fail repair .overflow last pending (by omega)
  | some z =>
    have kind := converted_kind eq
    cases z with
    | single | double => cases kind
    | integer z =>
      rw [eq] at out last
      rcases out with err | okVal
      · cases err
      cases okVal with
      | ordinary held _ =>
        exact mode repair ok tail aligned ((src.keep fr).keep ft) last
          (Control.Reference.keep (Control.Reference.keep cur fr) ft) pending (by omega) held

end

/-! The two paths past clsArgument are a comma with an omitted mode
and a call to atom. The result tag distinguishes a type error from a
number requiring integer conversion. -/

section
open Interactive.Entry (compared compared_eq)

verify_text L.clsArgument_28 .. L.clsValue_8

theorem continuation (repair : Correction P) (ok : CodeOK r.encoded.body)
    (pending : Spec.Pending) (rest : Code) :
    Expression.Continuation P w shadow r loc lines last pending rest textpc%L.clsValue_4
      (result loc (resume loc lines rest)) := by
  intro env ys s m gas v tail eq src a cur val enough
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let t := compared s .X15 1
  have fr : Frame s t [] := Frame.refl.cmp
  have path : Control.Path.exec 2 textpc%L.clsValue_4 s =
      Control.Path.exec 0 (if t.equal then textpc%L.typeMismatch else textpc%L.clsMode) t := by
    rw [Control.Path.more (textstep%L.clsValue_4 _),Control.Path.more (textstep%L.clsValue_8 _)]
  obtain ⟨u,last,same⟩ := Control.Path.reach a fr path j
  rw [same,←eq]
  cases val with
  | str tag slot =>
    have str : t.equal = true := by unfold t; rw [compared_eq,tag];decide
    rw [ite_eq_left str] at last
    exact Control.Active.fail repair .typeMismatch last pending (by omega)
  | @num v held =>
    have num : ¬t.equal = true := by
      unfold t
      rw [compared_eq,held.width_eq]
      cases v.kind <;> decide
    rw [ite_eq_right num] at last
    exact converted repair ok tail.toTail tail.aligned (src.keep fr) last (cur.keep fr) pending (by omega) (held.frame fr)

def targetPC (b : UInt8) : Int64 :=
  if b = 44 then textpc%L.clsArgument_32 else textpc%L.clsValue

theorem choose (a : Active w env shadow loc lines textpc%L.clsArgument_24 s m)
    (cur : Cursor last (packed xs) s) (gas : Nat) :
    ∃ t u, Frame s t [] ∧ Active w env shadow loc lines (targetPC (head xs)) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X1 44
  have fr : Frame s t [] := Frame.refl.cmp
  have eq : ∀ b : UInt8,
      (if (!(CPU.widen b == 44)) then (textpc%L.clsValue : Int64) else textpc%L.clsArgument_32) =
        targetPC b := by decide +kernel
  obtain ⟨mid,fst,rep,upper⟩ := Block.single a.here.rep
    (by change textpc%L.clsArgument_24 ≠ ImageIndex.pollPC;decide +kernel) (textstep%L.clsArgument_24 s)
  have jump : Block.atInstruction textpc%L.clsArgument_28 t =
      .ok (.internal,located (targetPC (head xs)) t) := by
    rw [←eq,←(show s.get .X1 = CPU.widen (head xs) from cur.head)]
    exact textstep%L.clsArgument_28 t
  obtain ⟨u,snd,last,kept⟩ := Block.single rep
    (by change textpc%L.clsArgument_28 ≠ ImageIndex.pollPC;decide +kernel) jump
  have stable := upper.trans kept
  exact ⟨t,u,fr,a.keep fr (a.toLive.move fr last stable),stable,
    (Statement.internal_cycle fst (gas+1)).trans (Statement.internal_cycle snd gas)⟩

end

/-! Discharge the CLS-specific argument obligation. The only remaining
call is the shared expression evaluator at atom. -/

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
