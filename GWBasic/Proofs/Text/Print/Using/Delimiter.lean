import GWBasic.Proofs.Text.Print.Using.Exit

/-! A separator advances past spaces. Only the end of the source, a colon or an apostrophe suppresses the final newline. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

open Entry.Test (Case Checks)
open Statement (delimiter)
variable {steps : List Nat}


private def separators : List Case := [⟨.eq,59,textpc%L.usingNext⟩,⟨.eq,44,textpc%L.usingNext⟩]

private theorem checks : Checks exec .X1 textpc%L.fieldOutput_64 textpc%L.fieldOutput_48 separators := by
  text_chain L.fieldOutput_48 to L.fieldOutput_64

theorem decideSeparator (cur : Cursor stop (packed xs) s) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.fieldOutput_48 s
      (if head xs = 59 ∨ head xs = 44 then textpc%L.usingNext else textpc%L.fieldOutput_64) t := by
  obtain ⟨t,fr,path⟩ := Path.test checks s
  have decision : ∀ b : UInt8, Entry.Test.select textpc%L.fieldOutput_64 (CPU.widen b) separators =
      if b = 59 ∨ b = 44 then textpc%L.usingNext else textpc%L.fieldOutput_64 := by decide +kernel
  rw [cur.head,decision] at path
  exact ⟨t,fr,path⟩

private def tests : List Case :=
  [⟨.eq,58,textpc%L.usingEnd⟩,⟨.ne,39,textpc%L.usingItem⟩]

private theorem endChecks : Checks exec .X1 textpc%L.usingEnd textpc%L.usingNext_8 tests := by
  text_chain L.usingNext_8 to L.usingEnd

theorem decideEnd (cur : Cursor stop (packed xs) s) (input : Input r xs) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.usingNext_4 s
      (if args xs = [] then textpc%L.usingEnd else textpc%L.usingItem) t := by
  have empty : args xs = [] ↔ delimiter (head xs) := Control.Path.empty input.toTail.toTokens
  have test := Path.step (textstep%L.usingNext_4 s)
  simp only [show s.get .X1 = CPU.widen (head xs) from cur.head,beq_iff_eq] at test
  by_cases z : head xs = 0
  · rw [z] at test
    rw [ite_eq_left (empty.mpr (.inl z))]
    exact ⟨s,.refl,test.extend (by decide)⟩
  have nz : CPU.widen (head xs) ≠ 0 := mt (Entry.Scan.byte_eq (v:=0)).mp z
  rw [ite_eq_right nz] at test
  obtain ⟨t,fr,path⟩ := Path.test endChecks s
  have decision : ∀ b : UInt8, Entry.Test.select textpc%L.usingEnd (CPU.widen b) tests =
      if b = 39 ∨ b = 58 then textpc%L.usingEnd else textpc%L.usingItem := by decide +kernel
  rw [cur.head,decision] at path
  simp only [empty,delimiter,z,false_or]
  exact ⟨t,fr,test.add path⟩

end GWBasic.Proofs.Text.Print.Using
