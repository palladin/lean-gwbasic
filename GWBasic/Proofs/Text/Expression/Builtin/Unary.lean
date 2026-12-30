import GWBasic.Proofs.Text.Expression.Builtin.Finish

/-! Unary functions validate the closing parenthesis before applying their type and range checks. -/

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

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


def Result (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f)
    (xs : Code) (pending : Spec.Pending) (done : Action.Done Datum) : Prop :=
  ∀ {env n s m v gas}, Waiting w env shadow r loc lines last c n xs textpc%L.functionDone s m →
    ValueAt st.floor n s m.data v → budget st xs ≤ gas + 300000 →
    Matches (Related P) (done env (env.state w pending) v) (Console.cycle .terminal gas (.running none m))

def Unary (P : Invariant) (f : Fn) : Prop :=
  ∀ {w shadow env r loc lines last target dst st n xs s m v gas}
    (c : Context st dst f) (pending : Spec.Pending) (done : Action.Done Datum),
    Top w env shadow r loc lines last target c.stack n xs (site f) s m →
    ValueAt st.floor n s m.data v → head xs = 41 → budget st xs + f.reserve + 575 ≤ gas →
    Result P w shadow r loc lines last c xs pending done →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.unary f.name v) done) (Console.cycle .terminal gas (.running none m))

theorem unary (repair : Correction P) (simple : multiple f = false) (op : Unary P f) :
    Operation P f := by
  intro w shadow env r loc lines last target dst st n zs xs s m v gas fuel c pending k
    _ used h val arity _ enough cont
  have ok : head xs = 41 := arity.resolve_left (by rw [simple];decide)
  obtain ⟨ts,eq⟩ : ∃ ts, args xs = .char ')' :: ts := (h.input.toTail.toTokens.begins 41).mp ok
  have order : afterFirst w fuel f v (args xs) =
      (Spec.Expression.unary f.name v >>= fun a => close a (args xs)) := by
    rw [single simple,eq]
    rfl
  rw [order,Action.bind]
  apply op c pending _ h val ok enough
  intro env' n' s' m' v' g waiting held le
  exact finish repair pending k used waiting held le cont

end Builtin

end GWBasic.Proofs.Text.Expression
