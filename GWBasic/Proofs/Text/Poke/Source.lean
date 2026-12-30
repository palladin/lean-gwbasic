import GWBasic.Proofs.Text.Poke.Select

/-! Unroll POKE in the same order as the actions of the specification. -/

namespace GWBasic.Proofs.Text.Poke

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
open Guest (Lookup)
variable {off : Nat} {tail : Code}


def data (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (off : Nat) : Success :=
  fun env st pair => perform .terminal st loc env (pair.1.natural 255)
    (fun env st byte => write loc lines tail off byte.toUInt8 env st pair.2)

def comma (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail xs : Code) : Action.Done Int :=
  fun env st z =>
    match xs with
    | .char ',' :: raw => perform .terminal st loc env (Spec.Expression.read w raw)
        (data loc lines tail z.toInt16.toUInt16.toNat)
    | _ => lift env (Spec.report .terminal st loc .syntaxError)

def address (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) : Success :=
  fun env st pair => perform .terminal st loc env pair.1.integer (comma w loc lines tail pair.2)

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.setup "POKE" w (args xs))
    (resume loc lines (rest xs))

theorem source :
    run w env pending loc lines xs =
    perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs))
      (address w loc lines (rest xs)) := by
  rw [run,Spec.Session.setup]
  dsimp only
  rw [Action.bind]
  congr 1
  funext e st pair
  obtain ⟨v,ys⟩ := pair
  dsimp only [address]
  rw [Action.bind]
  congr 1
  funext u after z
  dsimp only [comma]
  split
  · rename_i ts
    simp only [Action.bind,Action.environment]
    congr 1
    funext en s value
    obtain ⟨byte,tail⟩ := value
    dsimp only [data]
    congr 1
    funext env t b
    simp only [write,Guest.erase,Spec.Action.expect,decide_eq_true_eq]
    split
    · rename_i yes
      refine Eq.trans ?_ (ite_eq_left yes).symm
      simp only [Action.pure,Action.modifyEnv]
      exact checkEnd (xs:=tail) t
    · rename_i no
      exact (ite_eq_right no).symm
  · rename_i no
    split
    · exact (no _ rfl).elim
    · rfl

end GWBasic.Proofs.Text.Poke
