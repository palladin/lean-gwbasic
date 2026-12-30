import GWBasic.Proofs.Text.Print.Skip
import GWBasic.Proofs.Text.Print.Zone

/-! A trailing semicolon suppresses the newline. A comma first moves the cursor to the next zone, then follows the same path. -/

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


theorem separated (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n (.char c::xs) textpc%L.separator s m)
    (punct : Screen.punctuation c)
    (fit : (args (.char c::xs)).length ≤ steps.length + 1)
    (enough : cost (.char c::xs) ≤ gas+500) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (loop w env.width steps (spaces (args xs)) true) (Evaluation.resume loc lines (rest (.char c::xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,used,_⟩ := h.input.punct punct
  have := used.shorter
  have := paid used
  obtain ⟨j,rfl⟩ := splitGas gas 7655
  obtain ⟨g,t,u,low,last,eq⟩ := skip separator h.ok h.source h.active h.counter (b:=c.toNat.toUInt8)
    h.cursor h.input.toTail.toTokens.tail (Evaluation.skipNext h.input.toTail) input
    (by have := h.capacity;omega) j
  rw [eq,←Expression.trimmed h.input.toTail.toTokens.tail,←used.next]
  exact ih true last (by omega) pending (by omega)

theorem semicolon (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.separator s m)
    (hit : head xs = 59) (fit : (args xs).length ≤ steps.length + 1)
    (enough : cost xs ≤ gas+400) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (item w env.width i (none,args xs,trailing)) (next w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ';'::ts := Control.Path.symbol h.input.toTail.toTokens hit
  rw [(h.input.punct (by decide)).2.2]
  exact separated ih h (by decide) fit (by omega)

theorem comma (ih : ListOK P steps)
    (h : Focus w env shadow r loc lines stop n xs textpc%L.comma s m)
    (hit : head xs = 44) (fit : (args xs).length ≤ steps.length + 1)
    (enough : cost xs ≤ gas+400) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (item w env.width i (none,args xs,trailing)) (next w env.width steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ','::ts := Control.Path.symbol h.input.toTail.toTokens hit
  obtain ⟨k,t,le,path,fr,col,bound⟩ := zone env.bound h.active.column
  have := base (xs:=.char ','::ts)
  obtain ⟨g,rfl⟩ := splitGas gas k
  obtain ⟨u,last,kept,run⟩ := emitted h.machine.rep path g
  have done := h.update fr ⟨last,h.machine.area.upper kept⟩ kept _ bound col
  rw [run,(h.input.punct (by decide)).2.2]
  simp only [item,show (',' == ';') = false from rfl,BEq.rfl,Bool.or_true,ite_true,
    Action.bind,column,Action.write,Action.setColumn]
  exact Entry.output_match _ (separated ih done (by decide) fit (pending:=pending) (by omega))

end GWBasic.Proofs.Text.Print
