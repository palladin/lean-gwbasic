import GWBasic.Proofs.Text.Print.Using.Margin

/-! Only the hashes after the decimal point increment X7. The two scans share one induction over the unread mask. -/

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

variable {mask : String} {ls : List Char}

open High (HasByte)


inductive Part
  | integral | fractional

def Part.mode : Part → Scan
  | .integral => .whole
  | .fractional => .fraction

def Part.count : Part → Nat → Nat
  | .integral, _ => 0
  | .fractional, n => n

def Part.exit : Part → List Char → Int64
  | .integral, cs => if cs.head? == some '.' then textpc%L.fractionalHashes else textpc%L.maskEnd
  | .fractional, _ => textpc%L.maskEnd

abbrev countRegs : List XReg := [.X0,.X5,.X7]

def CodeOf (s : CPU.State) (c : Char) := ∀ b : UInt8, s.get .X0 = CPU.widen b ↔ c = Char.ofNat b.toNat

theorem hashPath (part : Part) (byte : CodeOf s '#') :
    ∃ t, Frame s t countRegs ∧ Path 5 part.mode.next s part.mode.startPC t ∧
      t.get .X5 = s.get .X5+1 ∧ t.get .X7 = s.get .X7+.ofNat 64 (part.count 1) := by
  have yes : (compared s .X0 35).equal = true := by
    rw [compared_eq,beq_iff_eq];exact (byte 35).mpr rfl
  let a := compared s .X0 35
  cases part with
  | integral =>
    have test := steps% L.fieldHashes_16 .. L.fieldHashes_20 from s
    rw [ite_eq_left yes] at test
    have path := test.add (Path.step (textstep%L.fieldHashes a))
    exact ⟨_,Frame.refl.cmp.put (by decide),path.extend (by decide),by simp [a,get_put,get_compared],
      by simp [a,get_put,get_compared,Part.count]⟩
  | fractional =>
    have test := steps% L.fractionalHashes_16 .. L.fractionalHashes_20 from s
    rw [ite_eq_right (by rw [yes];decide)] at test
    have path := test.add (steps% L.fractionalHashes_24 .. L.fractionalHashes_28 from a)
    let b := a.put .X7 (a.get .X7+1)
    have run := path.add (Path.step (textstep%L.fractionalHashes b))
    exact ⟨_,(Frame.refl.cmp.put (by decide)).put (by decide),run,
      by simp [b,a,get_put,get_compared],by simp [b,a,get_put,get_compared,Part.count]⟩

theorem endPath (part : Part) (byte : CodeOf s c) (no : c ≠ '#') (cs : List Char) :
    ∃ t, Frame s t [] ∧ Path 4 part.mode.next s (part.exit (c::cs)) t := by
  have ne : (compared s .X0 35).equal ≠ true := by
    change ¬ (compared s .X0 35).equal = true
    rw [compared_eq,beq_iff_eq];exact mt (byte 35).mp no
  let a := compared s .X0 35
  cases part with
  | integral =>
    have test := steps% L.fieldHashes_16 .. L.fieldHashes_20 from s
    rw [ite_eq_right ne] at test
    have path := test.add (steps% L.fieldHashes_24 .. L.fieldHashes_28 from a)
    have dot : (!(compared a .X0 46).equal) = true ↔ c ≠ '.' := by
      rw [Bool.not_eq_true',compared_eq,beq_eq_false_iff_ne,show a.get .X0 = s.get .X0 from rfl]
      exact not_congr (byte 46)
    simp only [dot,ite_not] at path
    simp only [Part.exit,List.head?_cons,beq_iff_eq,Option.some.injEq]
    exact ⟨_,Frame.refl.cmp.cmp,path⟩
  | fractional =>
    have test := steps% L.fractionalHashes_16 .. L.fractionalHashes_20 from s
    rw [ite_eq_left (by rw [Bool.not_eq_true'];exact Bool.eq_false_iff.mpr ne)] at test
    exact ⟨_,Frame.refl.cmp,test.extend (by decide)⟩

end GWBasic.Proofs.Text.Print.Using
