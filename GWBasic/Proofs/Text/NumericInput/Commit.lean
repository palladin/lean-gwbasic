import GWBasic.Proofs.Text.NumericInput.Resume

/-! Commit fields in order. The induction hypothesis runs on the updated workspace, including when a name occurs twice. An error stops at its own field. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry.Flow.Input (lastSpec moreSpec missing)
open Control (Active Live SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
variable {P : Invariant} {pairs : List (Variable × Value)}
open Entry.Packed (width)
open Entry.Scan.Extended.Conversion (inputSite deliveryRegs callRegs)
open Assignment (bank)
variable {input : Value} {budget : Nat}

theorem commit : Commit P := by
  intro w env shadow r req last stop xs ys names s m gas pairs atPair targets ok src active mode valid enough
  induction names generalizing w shadow xs ys s m gas pairs with
  | nil => exact False.elim (targets.nonempty rfl)
  | cons x names ih =>
    obtain ⟨k,a,ds,i,kind,rest,le,path,fa,buf,lt,eq,r',dest,ptr,read⟩ := pair atPair targets (.inr mode)
    cases eq
    cases read with
    | bad _ _ fail =>
      rw [Entry.Flow.Input.invalid fail rfl] at valid
      cases valid
    | @done b value zs price left step fb read source cur held =>
      have f := fa.trans (fb.weaken (by decide))
      obtain ⟨n,lim,run⟩ := path.add step
      obtain ⟨g,rfl⟩ := splitGas gas (0+n)
      obtain ⟨y,atValue,start⟩ := Control.Path.reach active f (run 0) g
      let budget := 5000000 + 3000*size ds + cost zs + 9
      have base : 2000000 ≤ budget := by unfold budget;omega
      have pay : budget+497 ≤ g := by unfold budget;omega
      have assign (ps : List (Variable × Value)) := write (P:=P) (env:=env) (req:=req)
        (pairs:=ps) (input:=value) (budget:=budget) (gas:=g) (src.keep f) atValue (buf.same fb.mem)
        ((fb.reg _ (by decide)).trans ptr) source cur atPair.high ((f.reg _ (by decide)).trans mode)
        ((fb.reg _ (by decide)).trans dest) held
      rw [start]
      cases r' with
      | last edge =>
        rw [lastSpec read] at valid
        split at valid
        · rename_i endAt
          cases valid
          exact assign [] (complete ok edge source endAt (by omega)) base pay
        cases valid
      | @more ds _ h =>
        by_cases sep : head zs = 44
        · obtain ⟨zs,eq⟩ := Control.Path.symbol source.tokens sep
          change _ = Token.char ',' :: zs at eq
          cases eq
          change Spec.field (unpack ys) = some (value,.char ',' :: unpack zs) at read
          rw [moreSpec read h.nonempty] at valid
          obtain ⟨ps,tail,rfl⟩ := Option.map_eq_some_iff.mp valid
          refine assign ps ?_ base pay
          intro w' shadow' t u fuel src' next prog addr data phase available
          obtain ⟨v,path,fr,pair⟩ := commas prog addr source data atPair.high
          obtain ⟨j,bound,steps⟩ := path
          obtain ⟨l,rfl⟩ := splitGas fuel (0+j)
          obtain ⟨z,atNext,go⟩ := Control.Path.reach next fr (steps 0) l
          rw [go]
          have := cost_tail (.char ',') zs
          have := Entry.Flow.size_le (List.suffix_cons (.char ',') ds)
          exact ih pair h (src'.keep fr) atNext ((fr.reg _ (by decide)).trans phase) tail
            (by unfold budget at available;omega)
        rw [missing read h.nonempty (noComma source sep)] at valid
        cases valid

end GWBasic.Proofs.Text.NumericInput
