import GWBasic.Proofs.Text.Loop.SaveStart

/-! Evaluate the start expression before rejecting double counters. A valid scalar is converted before the TO test. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Tokens)
open Entry (Frame get_put compared compared_eq located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Loop (At span narrowBytes)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended.Conversion (startSite limitSite stepSite)
open Statement (Fragment delimiter)
open Expression (Input args rest budget Caller)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code Token spaces Value NumericType Datum Variable)
open Spec.Session (lift perform invalidCounter)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys raw : Code} {i : Fin 26} {kind : NumericType}
  {P : Invariant} {pending : Spec.Pending} {start bound stride v : Value}


theorem startOperand (h : Focus w env shadow r loc lines stop n xs textpc%L.forLoop_36 s m)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (pending : Spec.Pending) (enough : budget {} xs+3599416 ≤ gas) :
    Matches (Related P) (startValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length
      env (env.state w pending) (.num v,args xs)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  obtain ⟨g,t,u,low,fr,last,target,eq⟩ :=
    widthOf h dest (dst:=textpc%L.forLoop_40) (textstep%L.forLoop_36 _) j
  obtain ⟨k,rfl⟩ := splitGas g 2
  let a := compared t .X8 8
  obtain ⟨b,hb,kb,eb⟩ := last.machine.step (textstep%L.forLoop_40 _) (k+1)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.forLoop_44 _) k
  have cmp : a.equal = true ↔ kind = .double := by
    rw [show a.equal = (t.get .X8 == 8) from rfl,target]
    cases kind <;> decide
  have fc : Frame s a [.X30,.X8] := fr.cmp
  have ready := last.move (rs:=[]) Frame.refl.cmp hc (kb.trans kc)
  rw [eq,eb,ec,startValue]
  change Matches _ (if kind = .double then _ else _) _
  change Focus _ _ _ _ _ _ _ _ _ (if a.equal then _ else _) _ _ at ready
  simp only [cmp] at ready
  by_cases double : kind = .double
  · rw [ite_eq_left double] at ready ⊢
    exact ready.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  rw [ite_eq_right double] at ready ⊢
  apply coerce startSite ready (val.frame fc) target pending
    (afterStart w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length (args xs))
    (need:=budget {} xs+3599002) (by omega) (by omega)
  intro e l o z count entry stack _ reg held typed left
  rw [←stack]
  exact saveStart entry double (reg.trans ((fc.reg _ (by decide)).trans dest)) held typed pending left

theorem readStart (h : Focus w env shadow r loc lines stop n xs textpc%L.forLoop_24 s m)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (trim : spaces raw = args xs)
    (pending : Spec.Pending) (enough : budget {} xs+3600000+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (startValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atomWithCredit 3600000 h pending _ trim (dst:=textpc%L.forLoop_28) (textstep%L.forLoop_24 _) enough
  intro e ys t u count d g used top result pay
  have ready := Evaluation.focus top
  have low := (top.saved.history _ _ rfl).2.low (h.machine.rep.state.data.pc s.pc)
  have depth := depthEq h.active ready.active low
  have pos := (top.saved.reg _ rfl).trans dest
  change 2328135+3600000+500000*(args ys).length+5*size ys ≤ g+41 at pay
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,last,eq⟩ := operand ready result.result (next:=textpc%L.forLoop_36)
    (textstep%L.forLoop_28 _) (fun a => textstep%L.forLoop_32 a) j
  rw [eq,←used.next,←depth]
  cases result.result with
  | str tag slot =>
    rw [startValue]
    split <;> exact last.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | num held =>
    exact startOperand last ((fr.reg _ (by decide)).trans pos) (held.frame fr) pending (by simp only [budget];omega)

end GWBasic.Proofs.Text.Loop
