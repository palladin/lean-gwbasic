import GWBasic.Proofs.Text.Expression.Coercion.Call

/-! Array indices use checked signed conversion followed by a nonnegative test. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Control (Correction)
open Spec (Code Datum)
open Spec.Session (perform)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {P : Invariant} {last : Nat} {n need : Nat} {v : Datum} {pending : Spec.Pending}
  {st : Stack} {b : UInt8}

namespace Coercion

open Calls (Space)

variable {q j : Nat} {z : Int16}

verify_text L.positiveIndex_12 .. L.positiveIndex_16

theorem indexCall (repair : Correction P) (pending : Spec.Pending) (done : Action.Done Nat)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.positiveIndex_12 s m)
    (val : Returned s m.data v) (enough : need + 373 ≤ gas) (reserve : 2000000 ≤ need)
    (cont : ∀ {t u i g}, Top w env shadow r loc lines last dst st n xs textpc%L.positiveIndex_20 t u →
      t.get .X17 = BitVec.ofNat 64 i → i ≤ 32767 → need ≤ g →
      Matches (Related P) (done env (env.state w pending) i)
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env v.natural done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 373
  obtain ⟨_,g,q,final,t,u,le,fr,last',sp,kept,out,run⟩ := callInteger h.machine (Space.live h)
    (by have := h.depth;omega) val (dst:=textpc%L.positiveIndex_16)
    (textstep%L.positiveIndex_12 _) (j+1)
  rw [run,Datum.natural,integer_eq]
  cases eq : integer v with
  | error err =>
    rw [eq] at out
    cases out
    exact (kept.active h.active fr last' sp).fail repair err pending (by omega)
  | ok z =>
    rw [eq] at out
    cases out with
    | ok held =>
      have top := Calls.recover h fr last' sp kept
      obtain ⟨l,rfl⟩ := splitGas g 1
      obtain ⟨b,hb,kb,eb⟩ := last'.step (textstep%L.positiveIndex_16 _) l
      rw [eb]
      rw [Action.bind,asInt,Action.pure]
      have upper := z.toInt_lt
      by_cases neg : z.toInt < 0
      · rw [ite_eq_left ((sign held).mpr neg)] at hb
        have live := top.move (Frame.refl (rs:=[])) hb kb
        rw [show decide (0 ≤ z.toInt) = false from decide_eq_false (by omega)]
        exact live.active.fail (gas:=l) repair .illegal pending (by omega)
      rw [ite_eq_right (mt (sign held).mp neg)] at hb
      have proof : decide (0 ≤ z.toInt) && decide (z.toInt ≤ (32767 : Nat)) := by simp;omega
      rw [proof]
      exact cont (g:=l) (top.move (Frame.refl (rs:=[])) hb kb) (valid held (by omega)) (by omega) (by omega)

end Coercion
end GWBasic.Proofs.Text.Expression
