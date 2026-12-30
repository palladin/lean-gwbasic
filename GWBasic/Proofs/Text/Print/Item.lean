import GWBasic.Proofs.Text.Print.Special
import GWBasic.Proofs.Text.Print.Separator

/-! Compare separators against the packed stream, then select the matching branch of the specification's item function. -/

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


private theorem other (notEmpty : xs ≠ []) (semi : ¬∃ ts, xs = .char ';'::ts)
    (comma : ¬∃ ts, xs = .char ','::ts) :
    perform .terminal (env.state w pending) loc env (item w env.width i (none,xs,trailing))
      (next w env.width steps loc k) =
    perform .terminal (env.state w pending) loc env (content w env.width xs) (next w env.width steps loc k) := by
  cases xs with
  | nil => contradiction
  | cons t ts =>
    cases t with
    | char d =>
      have s : d ≠ ';' := fun eq => semi ⟨ts,by rw [eq]⟩
      have c : d ≠ ',' := fun eq => comma ⟨ts,by rw [eq]⟩
      simp only [item,beq_iff_eq,Bool.or_eq_true,s,c,or_self,ite_false]
    | _ => rfl

theorem dispatch (numbers : Numbers) (fmt : Formatted P) (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.item s m)
    (nonempty : args xs ≠ []) (fit : (args xs).length ≤ steps.length + 1) (enough : cost xs ≤ gas+7) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (loop w env.width (i::steps) (args xs) trailing) (Evaluation.resume loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  have := base (xs:=xs)
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,last,eq⟩ := h.test 59 textpc%L.separator textpc%L.item_8
    (textstep%L.item _) (fun a => textstep%L.item_4 a) j
  rw [eq,step]
  by_cases semi : head xs = 59
  · rw [ite_eq_left semi] at last
    exact semicolon ih last semi fit (by omega)
  rw [ite_eq_right semi] at last
  obtain ⟨l,rfl⟩ := splitGas j 2
  obtain ⟨z,m',_,ready,run⟩ := last.test 44 textpc%L.comma textpc%L.item_16
    (textstep%L.item_8 _) (fun a => textstep%L.item_12 a) l
  rw [run]
  by_cases zone : head xs = 44
  · rw [ite_eq_left zone] at ready
    exact comma ih ready zone fit (by omega)
  rw [ite_eq_right zone] at ready
  have a := h.input.toTail.toTokens
  rw [other nonempty (mt (a.begins 59).mpr semi) (mt (a.begins 44).mpr zone)]
  exact special numbers fmt ih ready fit (by omega)

end GWBasic.Proofs.Text.Print
