import GWBasic.Proofs.Text.Loop.ReadStep
import GWBasic.Proofs.Text.Conditional.Choose

/-! TO and STEP are single bytes. Once the keyword is consumed, both readers skip exactly the leading spaces of the next operand. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Tokens)
open Entry (Frame get_put compared compared_eq located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Loop (At span narrowBytes)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended.Conversion (startSite limitSite stepSite)
open Statement (Fragment delimiter)
open Expression (Input args rest budget Caller)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code Token spaces Value NumericType Datum Variable)
open Spec.Session (lift perform invalidCounter)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys raw : Code} {i : Fin 26} {kind : NumericType}
  {P : Invariant} {pending : Spec.Pending} {start bound stride v : Value}


open Record (unpack expandByte)
open Entry.Store.Extended (tag)
open Entry.Flow (splitArgs)
variable {key : Spec.Keyword}

theorem keywordHead (a : Tokens xs) (key : Spec.Keyword)
    (test : ∀ c : UInt8, tag ((expandByte (Char.ofNat c.toNat)).headD (.char ' ')) =
      keywordByte key ↔ c = keywordByte key := by decide +kernel) :
    (∃ ts, args xs = .keyword key :: ts) ↔ head xs = keywordByte key := by
  constructor
  · rintro ⟨ys,eq⟩
    apply (a.symbol _ test).mp
    unfold args at eq
    generalize unpack xs = us at eq ⊢
    cases us with
    | nil => contradiction
    | cons y ys =>
      rw [splitArgs,Spec.Parser.splitStatement.split] at eq
      split at eq
      · contradiction
      split at eq
      · contradiction
      dsimp only at eq
      rw [(List.cons.inj eq).1];rfl
  · intro test
    obtain ⟨xs,rfl⟩ := (Conditional.leadingKey a).mp test
    exact ⟨args xs,rfl⟩

theorem consumedKey (a : Tokens (.keyword key :: xs)) :
    Expression.Consumed (.keyword key :: xs) (spaces xs) := by
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  have bytes := a.tail.length
  refine ⟨?_,?_,Expression.sameRest a.tail,(Expression.Taken.one (by rfl)).spaced⟩
  · rw [Expression.trimmed a.tail]
    exact Nat.lt_succ_of_le le
  · change size (spaces xs) < size xs + 1
    omega

theorem nextKey (h : Focus w env shadow r loc lines stop n (.keyword key::xs) pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (rem : key ≠ .rem := by decide) (dat : key ≠ .data := by decide)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t Control.Path.nextRegs ∧ Focus w env shadow r loc lines stop n (spaces xs) dst t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have a := h.input.toTail.toTokens
  have input := Conditional.afterKey h.input.suffix a rem dat
  obtain ⟨t,u,fr,last,cur,kept,eq⟩ := h.machine.next a.tail (b:=keywordByte key) h.cursor bl gas plain
  exact ⟨t,u,fr,⟨h.ok,input,h.source.keep fr,(Expression.Temps.Kept.upper (n:=n) kept).active fr h.active last,
    cur,last.area.count,by have := h.capacity;have := (consumedKey a).shorter;omega⟩,eq⟩

end GWBasic.Proofs.Text.Loop
