import GWBasic.Proofs.Text.Screen.AfterMode
import GWBasic.Proofs.Text.Screen.Range
import GWBasic.Proofs.Text.Control.Convert

/-! Synchronize conversion, overflow, the sign and range tests, and
the optional trailing comma of an evaluated CLS argument. -/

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

end GWBasic.Proofs.Text.Screen.Cls
