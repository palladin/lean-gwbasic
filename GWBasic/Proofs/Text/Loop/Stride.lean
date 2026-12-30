import GWBasic.Proofs.Text.Loop.Operand

/-! The last operand must end at a statement boundary before the counter or any stack entry is committed. -/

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


structure Limits (s : CPU.State) (depth : Nat) (kind : NumericType) (start bound : Value) : Prop where
  narrow : kind ≠ .double
  space : depth < Spec.frameLimit
  first : At s 880 start
  limit : At s (base depth+8) bound
  initialKind : start.kind = kind
  limitKind : bound.kind = kind

theorem Limits.same (h : Limits s depth kind start bound) (mem : t.mem = s.mem) :
    Limits t depth kind start bound :=
  {h with first := h.first.same mem, limit := h.limit.same mem}

private def tests : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.saveStride⟩,⟨.eq,39,textpc%L.saveStride⟩,⟨.ne,58,textpc%L.syntax⟩]

open Control.Path (more) in
private theorem checks : Entry.Test.Checks Control.Path.exec .X1 textpc%L.saveStride textpc%L.checkStride tests := by
  text_chain L.checkStride to L.saveStride

private theorem branch : ∀ b : UInt8, Entry.Test.select textpc%L.saveStride (CPU.widen b) tests =
    if delimiter b then textpc%L.saveStride else textpc%L.syntax := by decide +kernel

theorem endHeader (h : Focus w env shadow r loc lines stop n xs textpc%L.checkStride s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s stride) (typed : stride.kind = kind) (pending : Spec.Pending) (enough : 6400142 ≤ gas) :
    Matches (Related P) (afterStep ⟨loc,rest xs,lines⟩ (name i kind) start bound (args xs)
      env (env.state w pending) stride) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,low,fr,cur,last,eq⟩ :=
    Control.Path.test checks h.active h.cursor (gas:=gas) (need:=6400136) enough
  rw [branch] at last
  rw [eq,afterStep]
  have empty : args xs = [] ↔ delimiter (head xs) := Control.Path.empty h.input.toTail.toTokens
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at last
    rw [ite_eq_left (empty.mpr done)]
    exact saveStride last (h.source.keep fr) (h.input.toTail.finish h.input.aligned done)
      cur saved.narrow (saved.first.same fr.mem) (saved.limit.same fr.mem)
      saved.initialKind saved.limitKind typed ((fr.reg _ (by decide)).trans dest) (val.frame fr) saved.space pending low
  rw [ite_eq_right done] at last
  rw [ite_eq_right (mt empty.mp done)]
  exact last.syntaxError Control.Repair.correction pending (by omega)


theorem stepOperand (h : Focus w env shadow r loc lines stop n xs textpc%L.strideValue s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s v) (pending : Spec.Pending) (enough : 6400554 ≤ gas) :
    Matches (Related P) (stepValue ⟨loc,rest xs,lines⟩ (name i kind) start bound
      env (env.state w pending) (.num v,args xs)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 9
  obtain ⟨g,t,u,low,fr,last,target,eq⟩ :=
    widthOf h dest (dst:=textpc%L.strideValue_4) (textstep%L.strideValue _) j
  rw [eq]
  apply coerce stepSite last (val.frame fr) target pending
    (afterStep ⟨loc,rest xs,lines⟩ (name i kind) start bound (args xs)) (need:=6400142) (by omega) (by decide)
  intro e a b stride count ready stack mem reg held typed left
  exact endHeader ready (stack.symm ▸ saved.same (mem.trans fr.mem))
    (reg.trans ((fr.reg _ (by decide)).trans dest)) held typed pending left

end GWBasic.Proofs.Text.Loop
