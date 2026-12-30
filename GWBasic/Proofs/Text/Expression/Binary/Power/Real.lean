import GWBasic.Proofs.Text.Expression.Binary.Power.Domain
import GWBasic.Proofs.Interactive.Addition.Promote

/-! From the second converted operand, follow every real exponent through the physical stack and all arithmetic loops. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}


theorem decideBase (h : At n textpc%L.powerSignCheck s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (saved : FrameData m.data p x y.negative)
    (ok : Storable .single (magnitude x)) (valid : Storable .single (magnitude y))
    (nz : (magnitude y).m ≠ 0) (parts : Parts s (magnitude y))
    (enough : need+24574 ≤ gas) : Run n p need gas textpc%L.powerSignCheck s m
      (if denied x y then .error .illegal else compute x y) := by
  obtain ⟨i,rfl⟩ := splitGas gas 5
  obtain ⟨b,hb,k,eq⟩ := Calls.one h sp .X23 16 saved.sign (i+4)
  have f : Frame s (s.put .X23 (signWord x.negative)) [.X23] := Frame.refl.put (by decide)
  obtain ⟨t,fr,path⟩ := domain (x := x) (y := y) valid nz (parts.frame f) (by simp [get_put])
  obtain ⟨g,u,le,hu,k',eq'⟩ := hb.walk path i
  have kept := k.trans k'
  have ft := f.trans (fr.weaken (by simp))
  unfold branch at hu
  split
  · rename_i bad
    rw [ite_eq_left bad] at hu
    exact (invalid hu (sp.keep kept) hi (need := need) (gas := g) (by omega)).before
      h ft (.upper kept) (eq.trans eq')
  · rename_i good
    rw [ite_eq_right good] at hu
    exact (useBase hu (sp.keep kept) hi (saved.keep sp.lower hi kept) ok valid nz
      (by rw [fr.reg _ (by decide)];simp [get_put]) (parts.frame ft)
      (need := need) (gas := g) (by omega)).before h ft (.upper kept) (eq.trans eq')

theorem singleZero (single : x.kind = .single) (zero : (magnitude x).m = 0) : x.negative = false := by
  cases x with
  | integer | double => contradiction
  | single f => exact Entry.Conversion.sign_zero (p := .single) (bits := f.bits.toNat) zero

theorem singleValid (single : x.kind = .single) : Storable .single (magnitude x) := by
  cases x with
  | integer | double => contradiction
  | single f => exact Entry.Packed.storable_unpack _ _ f.bits.toNat_lt

theorem realRun (h : At n textpc%L.powerSplit s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (saved : FrameData m.data p x y.negative) (first : x.kind = .single)
    (second : y.kind = .single) (val : Holds s y) (enough : need+24588 ≤ gas) :
    Run n p need gas textpc%L.powerSplit s m (real x y) := by
  obtain ⟨num,ok⟩ := Entry.Scan.Extended.Arithmetic.number (p := .single) val second
  rw [realSpec (singleZero first)]
  split
  · rename_i empty
    have q := Path.step (textstep%L.powerSplit s)
    have z : (s.get .X17 == 0) = true := by
      rw [beq_iff_eq,←BitVec.toNat_inj,num.mantissa,empty];rfl
    rw [ite_eq_left z] at q
    obtain ⟨i,rfl⟩ := splitGas gas 1
    obtain ⟨g,u,le,hu,k,eq⟩ := h.walk q i
    exact (unit hu (sp.keep k) hi num.code (need := need) (gas := g) (by omega)).before
      h (Frame.refl (rs := regs)) (.upper k) eq
  · rename_i nz
    obtain ⟨t,fr,parts,path⟩ := splitExponent ok nz num
    obtain ⟨i,rfl⟩ := splitGas gas 14
    obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path i
    exact (decideBase hu (sp.keep k) hi (saved.keep sp.lower hi k) (singleValid first) ok nz
      parts (need := need) (gas := g) (by omega)).before h fr (.upper k) eq

end GWBasic.Proofs.Text.Expression.Binary.Power
