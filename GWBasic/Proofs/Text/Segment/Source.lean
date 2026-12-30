import GWBasic.Proofs.Text.Segment.Memory
import GWBasic.Proofs.Text.Evaluation.End

/-! Separate the marker test from the optional equals sign and value in DEF SEG. -/

namespace GWBasic.Proofs.Text.Segment

open Evaluation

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

variable {seg : Option Nat} {e : MachineData}
open ImageIndex (opcode)


def set (seg : Option Nat) (env : Spec.Environment) := {env with segment:=seg}

def assign (loc : Option Nat) (lines : List Spec.Line) (tail : Code) : Success :=
  fun env st pair => perform .terminal st loc env pair.1.integer
    (fun env st z => Evaluation.finish loc lines tail (set (some z.toInt16.toUInt16.toNat) env) st pair.2)

def argument (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (xs : Code) :=
  match xs with
  | .char '=' :: raw => perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w raw) (assign loc lines tail)
  | _ => Evaluation.finish loc lines tail (set none env) (env.state w pending) xs

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.setup "DEF" w (args xs))
    (resume loc lines (rest xs))

theorem reject (h : Input r xs) (bad : head xs ≠ 158) :
    run w env pending loc lines xs =
      lift env (Spec.report .terminal (env.state w pending) loc .syntaxError) := by
  have ne : (Spec.identifier (args xs)).1 ≠ "SEG" := by
    intro eq
    obtain ⟨ys,rfl⟩ := Screen.compressed (b:=158) h.aligned (name:="SEG") (by decide) (by decide) eq
    exact bad rfl
  rw [run,Spec.Session.setup]
  dsimp only
  generalize Spec.identifier (args xs) = pair at ne ⊢
  obtain ⟨name,tail⟩ := pair
  change name ≠ "SEG" at ne
  split
  · rename_i eq;exact (ne (Prod.mk.inj eq).1).elim
  · rfl

theorem accept (h : Input r (mark 158::xs)) :
    run w env pending loc lines (mark 158::xs) =
    argument w env pending loc lines (rest (spaces xs)) (args (spaces xs)) := by
  have tokens := h.toTail.toTokens
  have name : Spec.identifier (args (mark 158::xs)) = ("SEG",args xs) :=
    (marker_name tokens h.aligned (by decide)).1
  rw [run,Spec.Session.setup]
  dsimp only
  rw [name,trimmed tokens.tail,sameRest tokens.tail]
  split
  case h_2 => rename_i eq;exact False.elim (eq _ rfl)
  rename_i eq
  cases (Prod.mk.inj eq).2
  generalize spaces (args xs) = raw
  cases raw with
  | nil => rfl
  | cons t ts =>
    cases t with
    | char c =>
      by_cases eq : c='='
      · subst c
        simp only [argument,Action.bind,Action.pure,Action.modifyEnv]
        simp only [checkEnd]
        rfl
      · unfold argument
        split
        · rename_i h;exact (eq (Token.char.inj (List.cons.inj h).1)).elim
        · split
          · rename_i h;exact (eq (Token.char.inj (List.cons.inj h).1)).elim
          · rfl
    | _ => rfl

end GWBasic.Proofs.Text.Segment
