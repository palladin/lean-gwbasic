import GWBasic.Proofs.Text.Expression.Symbols.StoreIndex

/-! The first index is validated before a second expression can produce effects. -/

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


def close (ix : List Nat) (xs : Code) : Spec.Action (List Nat × Code) := do
  return (ix, ← closing xs)

def comma (w : Spec.Workspace) (fuel i : Nat) (xs : Code) : Spec.Action (List Nat × Code) := do
  if let .char ',' :: more := xs then
    let (y, tail) ← Spec.Expression.parse w fuel 0 more
    return ([i, ← y.natural], ← closing tail)
  return ([i], ← closing xs)

theorem one (no : ¬∃ ts, xs = .char ',' :: ts) :
    comma w fuel i xs = close [i] xs := by
  unfold comma
  split
  · exact False.elim (no ⟨_,rfl⟩)
  · rfl

theorem two (valid : Tokens xs) (input : Input r (spaces xs)) :
    perform .terminal (env.state w pending) loc env (comma w fuel i (.char ',' :: args xs)) done =
      perform .terminal (env.state w pending) loc env (Calls.indexAction w fuel (args (spaces xs)))
        (fun e s p => perform .terminal s loc e (close [i,p.1] p.2) done) := by
  simp only [comma,parse_trim w fuel 0 valid input,Calls.indexAction,close,Action.bind,Action.pure]

theorem first (valid : Tokens xs) (input : Input r (spaces xs)) :
    perform .terminal (env.state w pending) loc env (indices w (fuel+1) (args xs)) done =
      perform .terminal (env.state w pending) loc env (Calls.indexAction w fuel (args (spaces xs)))
        (fun e s p => perform .terminal s loc e (comma w fuel p.1 p.2) done) := by
  rw [indices,Calls.indexAction,parse_trim w fuel 0 valid input,Action.bind,Action.bind]
  congr 1
  funext e s arg
  cases arg
  simp only [Action.bind]
  rfl

def Indices (ix : List Nat) := ix.length ≤ 2 ∧ ∀ i ∈ ix, i ≤ 32767

def Result (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) {st : Stack} {dst ret : Int64}
    (ctx : Context st dst ret) (ptr : Nat) (dim : Bool) (sym : Symbol) (xs : Code)
    (pending : Spec.Pending) (done : Action.Done (List Nat × Code)) : Prop :=
  ∀ {env ys ix target n s m gas}, ix ≠ [] → Indices ix → Consumed xs ys →
    Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix) n ys textpc%L.selectName s m →
    s.get .X7 = .ofNat 64 ix.length → n+1+(args ys).length ≤ 255 → budget st ys + 475000 ≤ gas →
    Matches (Related P) (done env (env.state w pending) (ix,args ys))
      (Console.cycle .terminal gas (.running none m))

end GWBasic.Proofs.Text.Expression.Symbols
