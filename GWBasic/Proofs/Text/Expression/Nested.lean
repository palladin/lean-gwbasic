import GWBasic.Proofs.Text.Expression.Sign
import GWBasic.Proofs.Text.Expression.Bracket
import GWBasic.Proofs.Text.Listing.Read

/-! A recursive parse leaves the result at atomReady. The caller
owns the surrounding tag and consumes it when the incoming operator
is too weak to continue. Calls to atom and nested arguments both return via X28. -/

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

def precedence (tag : Nat) := if tag = 31 then 9 else 39 - tag

inductive Scope : Stack → Nat → Prop
  | outer {st : Stack} (empty : st.bytes = []) : Scope st 0
  | argument (st : Stack) : Scope (st.push 0) 0
  | sign (st : Stack) (b : UInt8) (tag : b = 43 ∨ b = 45) : Scope (st.push b) 8
  | group (st : Stack) (b : UInt8) (tag : Stack.group b) : Scope (st.push b) 0
  | binary (st : Stack) (b : UInt8) (tag : 31 ≤ b.toNat ∧ b.toNat < 39) :
      Scope (st.push b) (precedence b.toNat + 1)

def Finished (prec : Nat) (xs : Code) :=
  Incoming.priority (head xs) = 39 ∨ precedence (Incoming.priority (head xs)).toNat < prec

theorem Finished.all (h : Finished 0 xs) : Incoming.priority (head xs) = 39 :=
  h.resolve_right (Nat.not_lt_zero _)

theorem Finished.noPower (h : Finished 8 xs) : head xs ≠ 94 := by
  intro eq
  unfold Finished at h
  rw [eq] at h
  exact (by decide : ¬(Incoming.priority 94 = 39 ∨ precedence (Incoming.priority 94).toNat < 8)) h

def Parsed (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dst : Int64) (st : Stack) (xs : Code) (prec : Nat)
    (pending : Spec.Pending) (k : Success) : Prop :=
  ∀ {env ys n s m v gas}, Consumed xs ys → Finished prec ys →
    Top w env shadow r loc lines last dst st n ys textpc%L.atomReady s m →
    ValueAt st.floor n s m.data v → budget st ys ≤ gas →
    Matches (Related P) (k env (env.state w pending) (v,args ys))
      (Console.cycle .terminal gas (.running none m))

def Parse (P : Invariant) (fuel : Nat) : Prop :=
  ∀ {w shadow env r loc lines last dst st n xs prec s m gas} (pending : Spec.Pending) (k : Success),
    Top w env shadow r loc lines last dst st n xs textpc%L.unary s m →
    Init s → Scope st prec → 4 * (args xs).length + 2 ≤ fuel → budget st xs + 60 ≤ gas →
    Parsed P w shadow r loc lines last dst st xs prec pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (parse w fuel prec (args xs)) k)
      (Console.cycle .terminal gas (.running none m))

theorem parse_trim (w : Spec.Workspace) (fuel prec : Nat) (valid : Tokens xs) (input : Input r (spaces xs)) :
    parse w fuel prec (args xs) = parse w fuel prec (args (spaces xs)) := by
  cases fuel with
  | zero => rw [parse,parse] <;> simp
  | succ n => rw [parse,parse,input.spaces,trimmed valid]

theorem budget_push (st : Stack) (b : UInt8) (xs : Code) :
    budget (st.push b) xs = budget st xs + 650 := by
  simp only [budget,Stack.push]
  omega

theorem budget_punct (used : Consumed (.char c::xs) (spaces xs)) (valid : Tokens xs) (st : Stack) (b : UInt8) :
    budget (st.push b) (spaces xs) + 60 + 11 + leading (packed xs)*5 ≤ budget st (.char c::xs) := by
  rw [budget_push]
  have lt := used.shorter
  have len := valid.length
  unfold budget
  rw [show size (.char c::xs) = size xs + 1 from rfl]
  omega

end GWBasic.Proofs.Text.Expression
