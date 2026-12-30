import GWBasic.Proofs.Text.Expression.Symbols.Fetch

/-! Reduce variable syntax in primary to the shared subscript and fetch operations. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}

open Spec.Action (fetch resolve)
variable {action : Action.Done Datum}


def value (w : Spec.Workspace) (fuel : Nat) (sym : Symbol) (xs : Code) :
    Spec.Action (Datum × Code) := do
  let .char '(' :: ts := xs | return (← fetch w sym [], xs)
  let (ix, rest) ← indices w fuel ts
  return (← fetch w sym ix, rest)

theorem primary (id : Name r letter cs xs) :
    perform .terminal (env.state w pending) loc env
      (Spec.Expression.primary w (fuel+1) (args (source letter cs xs))) k =
    perform .terminal (env.state w pending) loc env
      (value w fuel (symbol env letter cs xs) (args (following xs))) k := by
  let done : Action.Done (Symbol × Code) :=
    fun e state p => perform .terminal state loc e (value w fuel p.1 p.2) k
  refine Eq.trans ?_ (read (w:=w) (env:=env) (pending:=pending) (loc:=loc) id done)
  have parsed := id.read
  rw [id.split] at parsed ⊢
  change Spec.identifier (.char (initial letter) :: text cs (args xs)) = _ at parsed
  have special : (initial letter) ≠ '"' ∧ (initial letter) ≠ '-' ∧ (initial letter) ≠ '+' ∧
      (initial letter) ≠ '(' :=
    (by decide +kernel : ∀ i : Fin 26, initial i ≠ '"' ∧ initial i ≠ '-' ∧ initial i ≠ '+' ∧
      initial i ≠ '(') letter
  change perform _ _ _ _ (Spec.Expression.primary w (fuel+1)
    (.char (initial letter) :: text cs (args xs))) _ = _
  rw [Spec.Expression.primary]
  · simp only [alpha,ite_true,parsed,Bool.eq_false_iff.mpr id.plain,Bool.false_eq_true,ite_false]
    rw [Action.bind]
    rfl
  all_goals simp [special.1,special.2.1,special.2.2.1,special.2.2.2]

theorem plain (no : ¬∃ ts, xs = .char '(' :: ts) :
    perform .terminal (env.state w pending) loc env (value w fuel sym xs) k =
      perform .terminal (env.state w pending) loc env (fetch w sym [])
        (fun e state v => k e state (v,xs)) := by
  rw [value,Action.bind]
  · rfl
  · exact fun ts e => no ⟨ts,e⟩

theorem subscript :
    perform .terminal (env.state w pending) loc env (value w fuel sym (.char '(' :: xs)) k =
      perform .terminal (env.state w pending) loc env (indices w fuel xs)
        (fun e state p => perform .terminal state loc e (fetch w sym p.1)
          (fun e' state' v => k e' state' (v,p.2))) := by
  rw [value,Action.bind]
  congr 1
  funext e s arg
  cases arg
  simp only [Action.bind]
  rfl

end GWBasic.Proofs.Text.Expression.Symbols
