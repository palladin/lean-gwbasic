import GWBasic.Proofs.Text.Loop.SaveLimit

/-! Evaluate TO's right operand in the environment returned by the first expression. Keep the saved start across conversion, including a warning. -/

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


theorem limitOperand (h : Focus w env shadow r loc lines stop n xs textpc%L.saveStart_32 s m)
    (narrow : kind ≠ .double) (first : At s 880 start) (x : start.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (pending : Spec.Pending) (enough : budget {} xs+4088412 ≤ gas) :
    Matches (Related P) (limitValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start
      env (env.state w pending) (.num v,args xs)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  obtain ⟨g,t,u,low,fr,last,target,eq⟩ :=
    widthOf h dest (dst:=textpc%L.saveStart_36) (textstep%L.saveStart_32 _) j
  rw [eq]
  apply coerce limitSite last (val.frame fr) target pending
    (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs))
    (need:=budget {} xs+4088000) (by omega) (by omega)
  intro e a b bound count ready stack mem reg held typed left
  rw [←stack]
  exact saveLimit ready narrow (first.same (mem.trans fr.mem)) x
    (reg.trans ((fr.reg _ (by decide)).trans dest)) held typed pending left

theorem readLimit (h : Focus w env shadow r loc lines stop n xs textpc%L.saveStart_20 s m)
    (narrow : kind ≠ .double) (first : At s 880 start) (x : start.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (trim : spaces raw = args xs)
    (pending : Spec.Pending) (enough : budget {} xs+4090000+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (limitValue w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atomWithCredit 4090000 h pending _ trim (dst:=textpc%L.saveStart_24) (textstep%L.saveStart_20 _) enough
  intro e ys t u count d g used top result pay
  have ready := Evaluation.focus top
  have low := (top.saved.history _ _ rfl).2.low (h.machine.rep.state.data.pc s.pc)
  have depth := depthEq h.active ready.active low
  have pos := (top.saved.reg _ rfl).trans dest
  change 2328135+4090000+500000*(args ys).length+5*size ys ≤ g+41 at pay
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,last,eq⟩ := operand ready result.result (next:=textpc%L.saveStart_32)
    (textstep%L.saveStart_24 _) (fun a => textstep%L.saveStart_28 a) j
  rw [eq,←used.next,←depth]
  cases result.result with
  | str tag slot => exact last.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | num held =>
    exact limitOperand last narrow ((keepStart low first).same fr.mem) x
      ((fr.reg _ (by decide)).trans pos) (held.frame fr) pending (by simp only [budget];omega)

end GWBasic.Proofs.Text.Loop
