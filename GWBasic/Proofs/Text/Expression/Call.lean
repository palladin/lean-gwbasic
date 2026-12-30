import GWBasic.Proofs.Text.Expression.Boundary
import GWBasic.Proofs.Text.Action
import GWBasic.Proofs.Text.Control.Tail
import GWBasic.Proofs.Interactive.Packed.Scalar

/-! Common call boundary for typed expressions. The return continuation
sees the updated variable environment, a suffix of the same line and
the concrete representation of the value. Failure, closure and polling
are observed through the same effect tree as the caller. -/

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

def address (i : Word) : Word := 73728 + (i <<< 8)

structure StringAt (d : MachineData) (i : Word) (str : String) : Prop where
  slot : i.toNat < 256
  short : str.length < 256
  bytes : ∀ c ∈ str.toList, c.toNat ≤ 255
  length : Mem.loadBytes d.dmem (address i) 1 = some [str.length.toUInt8]
  chars : ∀ j (h : j < (Variables.chars str).length),
    Mem.loadBytes d.dmem (address i + .ofNat 64 (j+1)) 1 = some [(Variables.chars str)[j]]

inductive Returned (s : CPU.State) (d : MachineData) : Datum → Prop where
  | num {v} (held : Holds s v) : Returned s d (.num v)
  | str {str} (tag : s.get .X15 = 1) (slot : StringAt d (s.get .X17) str) : Returned s d (.str str)

structure Input (r : Fragment) (xs : Code) : Prop extends Tail r xs where
  aligned : Aligned xs
  trimmed : ∀ ts, xs ≠ .char ' ' :: ts

theorem keyword {key : Spec.Keyword} (ok : CodeOK r.encoded.body)
    (start : normalized r = .keyword key :: xs)
    (notRem : key ≠ .rem := by decide) (notData : key ≠ .data := by decide) :
    Input r (spaces xs) := by
  have t := Tail.start ok
  rw [start] at t
  have shape : Shape .code (.keyword key :: unpack xs) := t.shape
  exact ⟨(t.drop (by cases key <;> first | contradiction | exact shape.step)).spaced,
    (afterKeyword start notRem notData).spaces,Interactive.Entry.Flow.space_free _⟩

abbrev Success := Action.Done (Datum × Code)

def Continuation (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment)
    (loc : Option Nat) (lines : List Spec.Line) (last : Nat) (pending : Spec.Pending)
    (rest : Code) (dst : Int64) (k : Success) : Prop :=
  ∀ {env ys s m gas v}, Input r ys → (splitArgs (unpack ys)).2 = rest →
    SourceAt w shadow r s loc lines last → Active w env shadow loc lines dst s m →
    Cursor last (packed ys) s → Returned s m.data v → 2328094 ≤ gas →
    Matches (Related P) (k env (env.state w pending) (v,(splitArgs (unpack ys)).1))
      (Console.cycle .terminal gas (.running none m))

def Read (P : Invariant) : Prop :=
  ∀ {w shadow env loc lines last r xs s m pc dst gas} (pending : Spec.Pending) (k : Success),
    CodeOK r.encoded.body → Input r xs →
    SourceAt w shadow r s loc lines last → Active w env shadow loc lines pc s m →
    Cursor last (packed xs) s → Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes →
    Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)) →
    pc ≠ ImageIndex.pollPC → 131499998 ≤ gas →
    Continuation P w shadow r loc lines last pending (splitArgs (unpack xs)).2 dst k →
    Matches (Related P) (Spec.Session.perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w (splitArgs (unpack xs)).1) k)
      (Console.cycle .terminal gas (.running none m))

end GWBasic.Proofs.Text.Expression
