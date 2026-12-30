import GWBasic.Proofs.Text.Expression.PopType

/-! A missing ')' is a syntax error even when the operand of a
numeric conversion is a string. The order of tests is observable. -/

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


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

open Interactive.Entry (compared compared_ge compared_eq get_compared read_compared read_put)

def group (b : UInt8) := b = 40 ∨ b = 2 ∨ b = 4 ∨ b = 8

def closingPC (b : UInt8) (v : Datum) (c : UInt8) : Int64 :=
  if c ≠ 41 then textpc%L.syntax
  else if isString v && b != 40 then textpc%L.typeMismatch else textpc%L.numericPop_16

verify_text L.numericPop_16 .. L.numericPop_24

theorem closeNumber {c : UInt8} (ch : s.get .X1 = CPU.widen c) :
    ∃ t, Frame s t [] ∧ Path 2 textpc%L.numericPop_8 s
      (if c ≠ 41 then textpc%L.syntax else textpc%L.numericPop_16) t := by
  let a := compared s .X1 41
  have p := (Path.step (textstep%L.numericPop_8 s)).add (Path.step (textstep%L.numericPop_12 a))
  have eq : (!a.equal) = true ↔ c ≠ 41 := by
    simp only [a,compared_eq,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 41))
  simp only [eq] at p
  exact ⟨a,Frame.refl.cmp,p⟩

theorem closeString {c : UInt8} {str : String} (ch : s.get .X1 = CPU.widen c)
    (op : s.get .X8 = CPU.widen b) :
    ∃ t, Frame s t [] ∧ Path 8 textpc%L.popOperator_52 s (closingPC b (.str str) c) t := by
  let a := compared s .X1 41
  have p := (Path.step (textstep%L.popOperator_52 s)).add (Path.step (textstep%L.popOperator_56 a))
  have eq : (!a.equal) = true ↔ c ≠ 41 := by
    simp only [a,compared_eq,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 41))
  unfold closingPC
  by_cases test : c ≠ 41
  · rw [ite_eq_left (eq.mpr test)] at p
    rw [ite_eq_left test]
    exact ⟨a,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (mt eq.mp test)] at p
  rw [ite_eq_right test]
  let d := compared a .X8 40
  have q := (p.add (Path.step (textstep%L.popOperator_60 a))).add (Path.step (textstep%L.popOperator_64 d))
  have tag : (!d.equal) = true ↔ b ≠ 40 := by
    simp only [d,a,compared_eq,get_compared,op,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 40))
  by_cases plain : b = 40
  · subst b
    rw [ite_eq_right (mt tag.mp (by simp))] at q
    have r := (q.add (Path.step (textstep%L.numericPop d))).add (Path.step (textstep%L.numericPop_4
      (compared d .X8 45)))
    have neq : (compared d .X8 45).equal ≠ true := by
      simp only [d,a,compared_eq,get_compared,op];decide
    rw [ite_eq_right neq] at r
    obtain ⟨t,fr,run⟩ := closeNumber (s := compared d .X8 45) (c := c) (by exact ch)
    rw [ite_eq_right test] at run
    exact ⟨t,Frame.refl.cmp.cmp.cmp.trans fr,r.add run⟩
  · rw [ite_eq_left (tag.mpr plain)] at q
    simp only [isString,Bool.true_and,bne_iff_ne,ite_eq_left plain]
    exact ⟨d,Frame.refl.cmp.cmp,q.extend (by decide)⟩

end Stack

end GWBasic.Proofs.Text.Expression
