import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Stop

/-! A successful product continues at the saved instruction with a single. Overflow returns immediately, even when more bits remain. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)

namespace Integer

open Spec.MBF.Product (guardBits normalize multiply)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (compared_lt get_tested tested_eq)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}


def use (next : Value → Evaluation Value) (result : Value × Bool) :=
  if result.2 then Evaluation.overflow (.ok result.1) else next result.1

def afterSquare (x : Value) (power : Int) (i : Nat) (y : Value) :=
  if power.natAbs.testBit i then use (integer.go x power i) (Value.binary .times y x)
  else integer.go x power i y

theorem step (x y : Value) (power : Int) (i : Nat) :
    integer.go x power (i+1) y = use (afterSquare x power i) (Value.binary .times y y) := by
  rw [integer.go]
  unfold use afterSquare
  cases Value.binary .times y y with
  | mk z b =>
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      split
      · cases Value.binary .times z x;rfl
      rfl
    rfl

theorem resume (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (state : State s x power i) (path : Times n need gas pc ep s m neg pair)
    (enough : budget st xs+65 ≤ need)
    (cont : Result P w shadow r loc lines last dst st n xs pending k)
    (next : Value → Evaluation Value)
    (pass : ∀ {t u z g}, Top w env shadow r loc lines last dst st n xs ep t u →
      State t x power i → Holds t z → z.kind = .single → (neg = false → z.negative = false) → need ≤ g →
      Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (next z)) k)
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (use next pair)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,g,atPC,t,u,le,fr,after,upper,res,eq⟩ := path
  rw [eq]
  cases res with
  | ok held single pos => exact pass (h.move fr after upper) (state.keep fr) held single pos le
  | overflow tag sign => exact deliver repair pending k (h.move fr after upper) (.warn tag sign) (by omega) cont

def Loop (P : Invariant) (i : Nat) :=
  ∀ {w shadow env r loc lines last dst st n xs s m gas x y power}
    (pending : Spec.Pending) (k : Action.Done Datum),
    Top w env shadow r loc lines last dst st n xs textpc%L.integerBit s m →
    State s x power i → i ≤ 16 → y.kind = .single → Number .single (magnitude y) s →
    (i = 0 → s.get .X23 = signWord y.negative) → budget st xs + 608 + 112*i ≤ gas →
    Result P w shadow r loc lines last dst st n xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer.go x power i y)) k)
      (Console.cycle .terminal gas (.running none m))

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
