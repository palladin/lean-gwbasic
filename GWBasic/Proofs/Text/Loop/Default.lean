import GWBasic.Proofs.Text.Loop.Keyword

/-! With no STEP the machine still runs the ordinary conversion and delimiter checks on the integer 1. -/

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


private theorem noStep (p : Spec.Cursor) (ok : depth < Spec.frameLimit) (narrow : kind ≠ .double)
    (no : ¬∃ ts, xs = .keyword .stride :: ts) :
    afterLimit w p (name i kind) depth start xs env (env.state w pending) bound =
      stepValue p (name i kind) start bound env (env.state w pending) (.int 1,xs) := by
  cases xs with
  | nil => rw [afterLimit,ite_eq_left ok]
  | cons x xs =>
    rw [afterLimit,ite_eq_left ok]
    · cases kind with
      | double => contradiction
      | integer | single => rfl
    · simp
    · exact fun ts eq => no ⟨ts,eq⟩

theorem defaultStep (h : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit_20 s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (no : head xs ≠ keywordByte .stride) (pending : Spec.Pending) (enough : 6400559 ≤ gas) :
    Matches (Related P) (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs)
      env (env.state w pending) bound) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 5
  let t := (((s.put .X15 2).put .X14 0).put .X23 0).put .X17 1
  have fr : Frame s t [.X15,.X14,.X23,.X17] := by unfold t; keep_registers
  have one : Holds t (.integer 1) := by
    refine ⟨?_,?_,?_⟩ <;> simp only [t,get_put,ite_true,reduceCtorEq,ite_false] <;> rfl
  have path : Expression.Path 5 textpc%L.saveLimit_20 s textpc%L.strideValue t :=
    steps% L.saveLimit_20 .. L.saveLimit_36 from s
  obtain ⟨g,u,low,last,kept,eq⟩ := h.machine.walk path j
  rw [eq,noStep _ saved.space saved.narrow (mt (keywordHead h.input.toTail.toTokens .stride).mp no)]
  exact stepOperand (h.move fr last kept) (saved.same fr.mem) ((fr.reg _ (by decide)).trans dest) one pending (by omega)


theorem selectStep (h : Focus w env shadow r loc lines stop n xs textpc%L.saveLimit_12 s m)
    (saved : Limits s env.stack.length kind start bound) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (pending : Spec.Pending) (enough : budget {} xs+4087000 ≤ gas) :
    Matches (Related P) (afterLimit w ⟨loc,rest xs,lines⟩ (name i kind) env.stack.length start (args xs)
      env (env.state w pending) bound) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,b,fr,last,run⟩ := h.test (keywordByte .stride) textpc%L.forStep textpc%L.saveLimit_20
    (textstep%L.saveLimit_12 _) (fun a => textstep%L.saveLimit_16 a) j
  have pos := (fr.reg .X2 (by decide)).trans dest
  rw [run]
  by_cases step : head xs = keywordByte .stride
  case neg =>
    rw [ite_eq_right step] at last
    exact defaultStep last (saved.same fr.mem) pos step pending (by simp only [budget] at enough;omega)
  rw [ite_eq_left step] at last
  obtain ⟨ys,rfl⟩ := (Conditional.leadingKey h.input.toTail.toTokens).mp step
  have use := consumedKey h.input.toTail.toTokens
  have short := use.shorter
  have bytes := use.bytes
  have cost := Evaluation.skipNext h.input.toTail
  obtain ⟨g,rfl⟩ := splitGas j (skipCost ys)
  obtain ⟨t,u,f,ready,eq⟩ := nextKey last (dst:=textpc%L.forStep_4) (textstep%L.forStep _) g
  rw [eq,show args (.keyword .stride :: ys) = .keyword .stride :: args ys from rfl,
    afterLimit,ite_eq_left saved.space,←use.next]
  exact readStep ready (saved.same (f.mem.trans fr.mem)) ((f.reg _ (by decide)).trans pos)
    (Expression.trimmed h.input.toTail.toTokens.tail).symm pending (by simp only [budget] at enough ⊢;omega)

end GWBasic.Proofs.Text.Loop
