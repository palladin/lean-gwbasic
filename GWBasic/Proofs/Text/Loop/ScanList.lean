import GWBasic.Proofs.Text.Loop.ScanWords

/-! A NEXT token or a comma in an active NEXT list always puts the following counter at a lexer boundary. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag tag_ok)


def InList (list : Bool) (xs : Code) := list = true → Loose xs

theorem skipList {next : Bool} (state : InList list (x::xs)) (eq : visit x list = .skip next) :
    InList next xs := by
  intro active
  rw [visit] at eq
  split at eq
  · contradiction
  split at eq
  · contradiction
  have yes := (Visit.skip.inj eq).trans active
  obtain ⟨prior,no⟩ := Bool.and_eq_true_iff.mp yes
  apply (state prior).tail
  simp [stopList] at no
  exact ⟨no.1.1.1.1,no.1.1.2,no.1.1.1.2,no.1.2,no.2⟩

theorem closeList (suf : List.IsSuffix (x::xs) r.encoded.body)
    (state : InList list (x::xs)) (eq : visit x list = .close) :
    Aligned xs ∧ (tokenBytes x).length = 1 := by
  rw [visit] at eq
  split at eq
  · contradiction
  split at eq
  · rename_i yes
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
    rcases yes with rfl | ⟨on,rfl⟩
    · exact ⟨Conditional.alignedAfter suf,rfl⟩
    exact ⟨(state on).comma.punct (by decide),rfl⟩
  contradiction

theorem afterClose (suf : List.IsSuffix (x::xs) r.encoded.body) (a : Tokens (x::xs))
    (align : Aligned xs) : Input r (spaces xs) := by
  have tail : Control.Tail r xs := ⟨a.tail,(List.suffix_cons _ _).trans suf,alignedShape align⟩
  exact ⟨tail.spaced,align.spaces,space_free _⟩

end GWBasic.Proofs.Text.Loop
