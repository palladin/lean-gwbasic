import GWBasic.Proofs.Text.Expression.Top

/-! The shared exit for every top-level value. Only a genuine infix
operator can prevent the quoted interpreter from returning to its caller. -/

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


/-- A string result refers to a slot allocated before the next free
slot, so evaluating a second operand preserves the first. -/
structure ValueAt (floor n : Nat) (s : CPU.State) (d : MachineData) (v : Datum) : Prop where
  result : Returned s d v
  slot : ∀ str, v = .str str → floor ≤ (s.get .X17).toNat ∧ (s.get .X17).toNat < n

theorem ValueAt.weaken {i j : Nat} (h : ValueAt i n s d v) (le : j ≤ i) : ValueAt j n s d v := by
  refine ⟨h.result,fun str eq => ?_⟩
  have := h.slot str eq;omega

theorem Returned.keep {rs : List XReg} {e : MachineData}
    (h : Returned s d v) (fr : Frame s t rs) (upper : CPU.PreservesUpper d e)
    (same : ∀ r ∈ [XReg.X23,.X15,.X14,.X17], r ∉ rs := by decide) : Returned t e v := by
  cases h with
  | num held => exact .num (held.frame fr same)
  | str tag slot =>
    apply Returned.str ((fr.reg _ (same _ (by decide))).trans tag)
    rw [fr.reg _ (same _ (by decide))]
    exact slot.keep upper

def budget (st : Stack) (xs : Code) := 2328135 + st.credit + 500000 * (args xs).length + 5 * size xs

def Next (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (dst : Int64) (st : Stack) (xs : Code) (pending : Spec.Pending)
    (k : Success) : Prop :=
  ∀ {env ys n s m v gas}, Consumed xs ys →
    Top w env shadow r loc lines last dst st n ys textpc%L.atomReady s m →
    ValueAt st.floor n s m.data v → budget st ys ≤ gas →
    Matches (Related P) (k env (env.state w pending) (v,args ys))
      (Console.cycle .terminal gas (.running none m))

/-- Return through the link saved at the outermost call to atom. -/
theorem finish (h : Top w env shadow r loc lines last dst {} n xs textpc%L.atomReady s m)
    (val : ValueAt 0 n s m.data v) (idle : Incoming.priority (head xs) = 39)
    (enough : budget {} xs ≤ gas)
    (cont : Continuation P w shadow r loc lines last pending (rest xs) dst k) :
    Matches (Related P) (k env (env.state w pending) (v,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  unfold budget at enough
  obtain ⟨left,rfl⟩ := splitGas gas 41
  obtain ⟨g,t,u,le,fr,last,kept,eq⟩ := Empty.done h.machine h.stack.top h.cursor.head idle left
  rw [h.link] at last
  have out := h.move fr last kept
  rw [eq]
  exact cont h.input rfl out.source out.active out.cursor (val.result.keep fr kept) (by omega)

end GWBasic.Proofs.Text.Expression
