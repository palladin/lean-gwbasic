import GWBasic.Proofs.Text.Print.Values

/-! Recognize USING and SPC at the start of an item. Every other name goes through ordinary expression evaluation. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


verify_text L.usingCommand .. L.usingCommand_4

def Formatted (P : Invariant) : Prop :=
  ∀ {w env shadow r loc lines stop n xs s m gas raw},
    Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_4 s m →
    spaces raw = args xs → (pending : Spec.Pending) → cost xs + 450000 ≤ gas →
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Text.printUsing w env.width raw)
      (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m))

theorem formatted (fmt : Formatted P)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand s m)
    (hit : head xs = 215) (enough : cost xs ≤ gas+400) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (content w env.width (args xs))
      (next w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ts,rfl⟩ := marker h.input.toTail.toTokens hit
  obtain ⟨id,input,used⟩ := usingSource h.input
  have := Evaluation.skipNext h.input.toTail
  have := paid used
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost ts)
  obtain ⟨t,u,_,last,eq⟩ := h.advance input used (dst:=textpc%L.usingCommand_4)
    (textstep%L.usingCommand _) j
  rw [eq,usingMask id,←used.next]
  exact fmt last (Expression.trimmed h.input.toTail.toTokens.tail).symm pending (by omega)

theorem special (numbers : Numbers) (fmt : Formatted P) (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item_16 s m)
    (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas+100) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (content w env.width (args xs))
      (next w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  have := base (xs:=xs)
  obtain ⟨j,rfl⟩ := splitGas gas 3
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.item_16 _) (j+2)
  have f : Frame s (compared s .X1 34) [] := Frame.refl.cmp
  obtain ⟨t,u,_,last,eq⟩ := (h.move f hb kb).test 215 textpc%L.usingCommand textpc%L.item_28
    (textstep%L.item_20 _) (fun a => textstep%L.item_24 a) j
  rw [eb,eq]
  by_cases use : head xs = 215
  · rw [ite_eq_left use] at last
    exact formatted fmt last use (by omega)
  rw [ite_eq_right use] at last
  obtain ⟨l,rfl⟩ := splitGas j 2
  obtain ⟨z,m',_,ready,run⟩ := last.test 210 textpc%L.printSpaces textpc%L.item_36
    (textstep%L.item_28 _) (fun a => textstep%L.item_32 a) l
  rw [run]
  by_cases space : head xs = 210
  · rw [ite_eq_left space] at ready
    exact spc ih ready space fit (by omega)
  rw [ite_eq_right space] at ready
  rw [plain (fun word => use (reserved h.input word)) (fun word => space (reserved h.input word))]
  exact readValue numbers ih ready fit (by omega)

end GWBasic.Proofs.Text.Print
