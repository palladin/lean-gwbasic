import GWBasic.Proofs.Text.Expression.Nested

/-! A More call starts with one operand consumed. The caller still
owns the surrounding operator, so a delimiter does not pop it here.
The predicate on the lookahead limits the outstanding case to operators. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

variable {zs : Code}

def More (P : Invariant) (fuel : Nat) (look : Code → Prop := fun _ => True) : Prop :=
  ∀ {w shadow env r loc lines last dst st n xs ys prec s m v gas} (pending : Spec.Pending) (k : Success),
    Scope st prec → st.room xs → Consumed xs ys →
    Top w env shadow r loc lines last dst st n ys textpc%L.atomReady s m →
    ValueAt st.floor n s m.data v → 4 * (args ys).length ≤ fuel →
    budget st ys ≤ gas → look ys → Parsed P w shadow r loc lines last dst st xs prec pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.more w (fuel+1) prec v (args ys)) k)
      (Console.cycle .terminal gas (.running none m))

def InfixCase (P : Invariant) : Prop :=
  ∀ fuel, (∀ i ≤ fuel, Parse P i) → (∀ i < fuel, More P i) →
    More P fuel (fun xs => Incoming.priority (head xs) ≠ 39)

theorem more (binary : InfixCase P) (sub : ∀ i ≤ fuel, Parse P i) (earlier : ∀ i < fuel, More P i) :
    More P fuel := by
  intro w shadow env r loc lines last dst st n xs ys prec s m v gas pending k scope room used h val
    depth enough _ cont
  by_cases idle : Incoming.priority (head ys) = 39
  · have no := Incoming.noneOfPriority h.input.toTail.toTokens h.input.aligned idle
    rw [Spec.Expression.more,no]
    exact cont used (.inl idle) h val enough
  exact binary fuel sub earlier pending k scope room used h val depth enough idle cont

theorem next (after : More P fuel) (scope : Scope st prec) (room : st.room xs)
    (depth : 4 * (args xs).length ≤ fuel)
    (cont : Parsed P w shadow r loc lines last dst st xs prec pending k) :
    Next P w shadow r loc lines last dst st xs pending (fun env state a =>
      perform .terminal state loc env (Spec.Expression.more w (fuel+1) prec a.1 a.2) k) := by
  intro env ys n s m v gas used h val enough
  exact after pending k scope room used h val (by have := used.shorter;omega) enough trivial cont

end GWBasic.Proofs.Text.Expression
