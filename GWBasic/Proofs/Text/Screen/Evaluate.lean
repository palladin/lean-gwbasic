import GWBasic.Proofs.Text.Screen.Integer
import GWBasic.Proofs.Text.Screen.Cls
import GWBasic.Proofs.Text.Expression.Call

/-! The two paths past clsArgument are a comma with an omitted mode
and a call to atom. The result tag distinguishes a type error from a
number requiring integer conversion. -/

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

end GWBasic.Proofs.Text.Screen.Cls
