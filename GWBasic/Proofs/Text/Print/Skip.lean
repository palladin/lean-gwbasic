import GWBasic.Proofs.Text.Print.Cost

/-! PRINT and the separators have inline loops for skipping spaces. The source buffer bounds the time spent in either loop. -/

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


open Entry (SpaceLoop leading)
open Statement (Drop Cursor)

verify_text L.print .. L.printSpace_20
verify_text L.separator .. L.nextItemSpace_20

theorem first : Drop Control.Path.region textpc%L.print textpc%L.itemEnd := by
  constructor
  · intro gas s; exact more (textstep%L.print s)
  · change SpaceLoop exec textpc%L.printSpace textpc%L.itemEnd
    space_steps more (textstep%L.printSpace) (textstep%L.printSpace_4)
      (textstep%L.printSpace_8) (textstep%L.printSpace_12)
      (textstep%L.printSpace_16) (textstep%L.printSpace_20)

theorem separator : Drop Control.Path.region textpc%L.separator textpc%L.nextItem := by
  constructor
  · intro gas s; exact more (textstep%L.separator s)
  · change SpaceLoop exec textpc%L.nextItemSpace textpc%L.nextItem
    space_steps more (textstep%L.nextItemSpace) (textstep%L.nextItemSpace_4)
      (textstep%L.nextItemSpace_8) (textstep%L.nextItemSpace_12)
      (textstep%L.nextItemSpace_16) (textstep%L.nextItemSpace_20)

theorem skip (drop : Drop Control.Path.region pc dst)
    (ok : Entry.Store.Extended.CodeOK r.encoded.body)
    (src : Control.SourceAt w shadow r s loc lines stop)
    (h : Control.Active w env shadow loc lines pc s m) (scratch : Expression.Temps.Count m.data n)
    (cur : Cursor stop (b::packed xs) s) (tokens : Control.Tokens xs)
    (limit : skipCost xs ≤ 6382) (input : Input r (spaces xs)) (capacity : n+(args (spaces xs)).length ≤ 255)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Focus w env shadow r loc lines stop n (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+7655) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,fr,next,path⟩ := drop.run cur 0
  rw [tokens.bytes] at next
  unfold skipCost at limit
  obtain ⟨j,cost⟩ := splitGas (gas+7655) (0+4+leading (packed xs)*6+1)
  have a : At n pc s m := ⟨h.here.rep,Expression.Temps.Area.live h scratch⟩
  obtain ⟨u,last,k,eq⟩ := a.path path j
  exact ⟨j,t,u,by omega,⟨ok,input,src.keep fr,(Expression.Temps.Kept.upper (n:=n) k).active fr h last,
    next,last.area.count,capacity⟩,by rw [cost,eq]⟩

end GWBasic.Proofs.Text.Print
