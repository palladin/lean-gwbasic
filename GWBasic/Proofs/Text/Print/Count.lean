import GWBasic.Proofs.Text.Print.Cost

/-! Continue the same list after SPC. The assembly consumes the closing parenthesis and any spaces before printing the padding. -/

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


theorem pad (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n (.char ')'::xs) textpc%L.printSpaces_32 s m)
    (fit : (args (.char ')'::xs)).length ≤ steps.length)
    (value : s.get .X17 = .ofNat 64 len) (small : len ≤ 255)
    (enough : cost (.char ')'::xs) ≤ gas) :
    Matches (Related P) (spaced w env.width steps loc
      (Evaluation.resume loc lines (rest (.char ')'::xs))) (args xs) env (env.state w pending) len)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have := Evaluation.skipNext h.input.toTail
  have := paid used
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,fr,last,eq⟩ := h.advance input used (dst:=textpc%L.printSpaces_36)
    (textstep%L.printSpaces_32 _) j
  obtain ⟨g,rfl⟩ := splitGas j 1306
  obtain ⟨i,a,b,low,after,run⟩ := spaceRow last ((fr.reg _ (by decide)).trans value) small g
  rw [eq,run,spaced,row,String.length_ofList,String.toList_ofList,List.length_replicate,renderedSpaces]
  apply Entry.output_match _
  apply Entry.output_match _
  dsimp only [resume]
  rw [←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  exact ih true after (by have := used.shorter;omega) pending (by omega)

end GWBasic.Proofs.Text.Print
