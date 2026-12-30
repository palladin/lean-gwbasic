import GWBasic.Proofs.Text.Assignment.Number

/-! Assignment converts to the destination type. Integer overflow aborts and a single-precision warning resumes with the saturated value. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}


open Entry.Scan.Extended (region exec)
open Entry.Scan.Extended.Conversion (storeSite callRegs)
open Entry.Packed (width)

theorem coerce (kind : sym.kind = some ty) (st : Spec.State) :
    perform .terminal st loc env (Spec.Action.store w sym ix (.num value)) done =
      perform .terminal st loc env (Spec.Action.liftEval (value.coerceTo ty))
        (fun e t x => perform .terminal t loc e (put w sym ix (.num x)) done) := by
  rw [storeEq,Action.bind,Symbol.coerce,kind]
  simp only [Datum.number,Action.bind,Action.pure]

theorem convert (h : Focus w env shadow r loc lines last n xs textpc%L.assignConvert s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (kind : sym.kind = some ty)
    (held : Holds s value) (addr : s.get .X2 = .ofNat 64 pos) (target : s.get .X8 = width ty)
    (enough : 2000403 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.store w sym ix (.num value)) (continueAt loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 403
  obtain ⟨l,t,lo,out⟩ := storeSite.run held target g
  rw [coerce kind]
  generalize cv : value.coerceTo ty = result at out ⊢
  cases out with
  | ok fr val path =>
    obtain ⟨u,last,k,eq⟩ := scanned h.machine path
    rw [eq]
    exact number (h.move fr last k) place endAt (.number (input:=value) kind (by rw [cv];rfl))
      val ((fr.reg _ (by decide)).trans addr) (by omega)
  | error fr path =>
    obtain ⟨u,last,k,eq⟩ := scanned h.machine path
    rw [eq]
    exact (h.move fr last k).active.fail Control.Repair.correction .overflow pending (by omega)
  | warning fr column val path =>
    have final : region.cut textpc%L.storePacked = true := by decide +kernel
    unfold Spec.emit exec at path
    rw [Block.exit final l t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) h.machine.rep path
    have after : At n textpc%L.storePacked t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same,Spec.Action.liftEval,Action.bind,Action.write]
    exact Entry.output_match _ (number (h.update fr after kept 0 (Nat.zero_le _) column) place endAt
      (.number (input:=value) kind (by rw [cv];rfl)) val ((fr.reg _ (by decide)).trans addr) (by omega))

end GWBasic.Proofs.Text.Assignment
