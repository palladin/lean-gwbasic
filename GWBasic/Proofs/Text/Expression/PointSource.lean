import GWBasic.Proofs.Text.Expression.NumberSource

/-! A dot reaching the operand decoder on its own did not form a decimal
token. The following text starts at a fresh scanner boundary. -/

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

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)

variable {v : Value}

open Spec.Tokenizer

theorem decimalToken (cs : List Char) :
    ∃ v, (decimal false cs).1 = [.numeric v] := by
  dsimp only [decimal,Id.run,pure,Pure.pure]
  generalize digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · contradiction
  split <;> exact ⟨_,rfl⟩

theorem afterPoint (h : Aligned (.char '.' :: xs)) : Aligned xs := by
  obtain ⟨k,target,cs,ok,eq⟩ := h
  cases k with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have same : unpack (Record.pack (k+1) target (c::cs)) = .char '.' :: unpack xs := by rw [←eq];rfl
      have point : c = '.' := by
        rcases Screen.initial ok same rfl (by decide) with a | b
        · exact a.symm
        · have rev : ∀ b : UInt8, '.' = (Char.ofNat b.toNat).toUpper → Char.ofNat b.toNat = '.' :=
            by decide +kernel
          specialize rev c.toNat.toUInt8
          rw [Interactive.Entry.Store.printable_byte (ok c (by simp)),Char.ofNat_toNat] at rev
          exact rev b
      subst c
      rw [Record.pack] at eq
      dsimp only [chunk] at eq
      split at eq
      · rename_i test
        have no : target = false := by cases target <;> first | rfl | contradiction
        subst target
        obtain ⟨v,token⟩ := decimalToken ('.'::cs)
        rw [token] at eq
        simp [Record.unit,show '.'.isAlpha = false by rfl] at eq
      · change .char '.' :: xs = .char '.' :: Record.pack k _ cs at eq
        exact ⟨_,_,_,ok.tail,(List.cons.inj eq).2⟩

theorem pointInput (h : Input r (.char '.' :: xs)) :
    Input r (spaces xs) ∧ Consumed (.char '.' :: xs) (spaces xs) := by
  have shape : Shape .code (.char '.' :: unpack xs) := h.shape
  exact ⟨⟨(h.toTail.drop shape.step).spaced,(afterPoint h.aligned).spaces,space_free _⟩,
    consumedChar h.toTail.toTokens (Nat.lt_succ_self _) rfl rfl⟩

end Number


end GWBasic.Proofs.Text.Expression
