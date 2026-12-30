import GWBasic.Proofs.Text.Loop.Stride

/-! The expression evaluator may allocate variables and strings. It preserves the loop fields and the frame count in low memory. -/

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


private theorem depthOf {x y : Nat} (a : x ≤ Spec.frameLimit) (b : y ≤ Spec.frameLimit)
    (h : Entry.Flow.Stack.count x = Entry.Flow.Stack.count y) : y = x := by
  have eq := congrArg UInt8.toNat h
  change 24*x%256 = 24*y%256 at eq
  unfold Spec.frameLimit at a b
  omega

theorem depthEq (a : Active w env shadow loc lines pc s m)
    (b : Active w e shadow loc lines dst t u) (keep : Caller.Keep s t) :
    e.stack.length = env.stack.length := by
  have buf := keep.bytes a.frames.size (by decide) (by simp)
  exact depthOf a.frames.fits b.frames.fits ((bytesAt.cons.mp buf).1.symm.trans (bytesAt.cons.mp b.frames.size).1)

theorem keepStart (keep : Caller.Keep s t) (first : At s 880 start) : At t 880 start :=
  keep.bytes first (by decide) (by rw [span];have := Entry.Packed.size_le start.kind;omega)

theorem Limits.retained (h : Limits s depth kind start bound) (keep : Caller.Keep s t) :
    Limits t depth kind start bound := by
  have := Entry.Flow.Loop.room h.space
  refine {h with first := keepStart keep h.first, limit := keep.bytes h.limit ?_ ?_}
  · unfold base;omega
  · rw [span];have := Entry.Packed.size_le bound.kind;omega

theorem readStep (h : Focus w env shadow r loc lines stop n xs textpc%L.forStep_4 s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (trim : spaces raw = args xs) (pending : Spec.Pending) (enough : budget {} xs+4080000+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (stepValue ⟨loc,rest xs,lines⟩ (name i kind) start bound))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atomWithCredit 4080000 h pending _ trim (dst:=textpc%L.forStep_8) (textstep%L.forStep_4 _) enough
  intro e ys t u count d g used top result pay
  have ready := Evaluation.focus top
  have low := (top.saved.history _ _ rfl).2.low (h.machine.rep.state.data.pc s.pc)
  have depth := depthEq h.active ready.active low
  have pos := (top.saved.reg _ rfl).trans dest
  change 2328135+4080000+500000*(args ys).length+5*size ys ≤ g+41 at pay
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,last,eq⟩ := operand ready result.result (next:=textpc%L.strideValue)
    (textstep%L.forStep_8 _) (fun a => textstep%L.forStep_12 a) j
  rw [eq,←used.next]
  cases result.result with
  | str tag slot => exact last.active.fail Control.Repair.correction .typeMismatch pending (by omega)
  | num held =>
    exact stepOperand last (by rw [depth];exact (saved.retained low).same fr.mem)
      ((fr.reg _ (by decide)).trans pos) (held.frame fr) pending (by omega)

end GWBasic.Proofs.Text.Loop
