import GWBasic.Proofs.Text.Print.Count

/-! Check the right delimiter before converting the SPC operand, even when the operand has the wrong type or overflows a byte. -/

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


theorem operand (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces_16 s m)
    (trim : spaces raw = args xs) (fit : (args xs).length ≤ steps.length + 1)
    (enough : cost xs ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w raw)
      (countSpaces w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  apply readItem h trim pending _ (dst:=textpc%L.printSpaces_20) (textstep%L.printSpaces_16 _)
    (by omega)
  intro e ys t u count d g used top result wide pay
  have := base (xs:=ys)
  have := used.shorter
  obtain ⟨j,rfl⟩ := splitGas g 2
  obtain ⟨a,b,fr,kept,after,eq⟩ := Expression.Calls.check top 41 textpc%L.printSpaces_28
    (textstep%L.printSpaces_20 _) (fun a => textstep%L.printSpaces_24 a) j
  rw [eq,←wide,←used.next]
  dsimp only [countSpaces]
  by_cases yes : head ys = 41
  · rw [ite_eq_left yes] at after
    obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char ')' :: ts := Control.Path.symbol top.input.toTail.toTokens yes
    obtain ⟨_,_,hi⟩ := top.input.punct (by decide)
    rw [hi]
    apply Expression.Coercion.byteCall Control.Repair.correction pending _ after
      (result.result.keep fr kept) (next:=textpc%L.printSpaces_32)
      (textstep%L.printSpaces_28 _) (need:=cost (.char ')'::ts)) (by omega) (by omega)
    intro z c i gas ready val lim low
    exact pad ih (Evaluation.focus ready) (by omega) val lim low
  rw [ite_eq_right yes] at after
  have no : ¬∃ ts, args ys = .char ')' :: ts := mt (top.input.toTail.toTokens.begins 41).mpr yes
  split
  · rename_i ts eq;exact (no ⟨ts,eq⟩).elim
  exact after.active.syntaxError Control.Repair.correction pending (by omega)


theorem leftParen (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.printSpaces_4 s m)
    (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas) :
    Matches (Related P) (spacesCall w env.width steps loc
      (Evaluation.resume loc lines (rest xs)) env pending (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  have := base (xs:=xs)
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,last,eq⟩ := h.require 40 textpc%L.printSpaces_12
    (textstep%L.printSpaces_4 _) (fun a => textstep%L.printSpaces_8 a) j
  rw [eq]
  unfold spacesCall
  by_cases yes : head xs = 40
  · rw [ite_eq_left yes] at last
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens yes
    obtain ⟨input,used,hi⟩ := h.input.punct (by decide)
    have := Evaluation.skipNext h.input.toTail
    have := paid used
    obtain ⟨g,rfl⟩ := splitGas j (skipCost ts)
    obtain ⟨a,b,_,ready,run⟩ := last.advance input used (dst:=textpc%L.printSpaces_16)
      (textstep%L.printSpaces_12 _) g
    rw [hi,run,←used.next]
    exact operand ih ready (Expression.trimmed h.input.toTail.toTokens.tail).symm
      (by have := used.shorter;omega) (by omega)
  rw [ite_eq_right yes] at last
  have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr yes
  split
  · rename_i ts eq;exact (no ⟨ts,eq⟩).elim
  exact last.active.syntaxError Control.Repair.correction pending (by omega)

end GWBasic.Proofs.Text.Print
