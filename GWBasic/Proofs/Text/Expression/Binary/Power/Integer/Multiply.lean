import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.High

/-! Every single-precision multiply in the integer exponent loop implements the specification's exact MBF product. -/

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
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)

namespace Integer

open Spec.MBF.Product (guardBits normalize multiply)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (compared_lt get_tested tested_eq)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}


theorem binary (l : x.kind = .single) (r : y.kind = .single) :
    Value.binary .times x y =
      Spec.MBF.finish .single (x.negative != y.negative) (multiply .single (magnitude x) (magnitude y)) := by
  cases x <;> cases y <;> first | contradiction | rfl

theorem times (h : At n textpc%L.roundedProduct s m) (l : x.kind = .single) (r : y.kind = .single)
    (tag : s.get .X15 = 4) (sign : s.get .X23 = signWord (x.negative != y.negative))
    (expo : s.get .X14 = .ofInt 64 (magnitude x).e + .ofInt 64 (magnitude y).e)
    (mag : (s.get .X17).toNat = (magnitude x).m * (magnitude y).m)
    (link : CPU.returnPC s .X30 = dst) (valid : addressOK ImageIndex.codeSize dst)
    (enough : need+49 ≤ gas) :
    Times n need gas textpc%L.roundedProduct dst s m (x.negative != y.negative) (Value.binary .times x y) := by
  have lhs := singleValid l
  have rhs := singleValid r
  obtain ⟨lx,hx,_⟩ := Entry.Arithmetic.limits lhs
  obtain ⟨ly,hy,_⟩ := Entry.Arithmetic.limits rhs
  have exp : (s.get .X14).toNat = (magnitude x).e.toNat + (magnitude y).e.toNat := by
    rw [expo,←BitVec.ofInt_add,BitVec.toNat_ofInt];omega
  have product := Entry.Arithmetic.Multiply.range lhs rhs
  obtain ⟨ep,t,fr,q,shape⟩ := prepare (num := (magnitude x).m * (magnitude y).m / 2^32) exp
    (by rw [mag]) (by omega) product
  obtain ⟨i,rfl⟩ := splitGas gas 10
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk q i
  have after := prepared hu shape ((fr.reg _ (by decide)).trans tag)
    ((fr.reg _ (by decide)).trans sign) (by rw [CPU.returnPC,fr.reg _ (by decide)];exact link)
    valid (need := need) (gas := g) (by omega)
  rw [binary l r]
  exact after.before h fr k eq

theorem productWord {a b : Word} (l : x.kind = .single) (r : y.kind = .single)
    (left : a.toNat = (magnitude x).m) (right : b.toNat = (magnitude y).m) :
    (a*b).toNat = (magnitude x).m * (magnitude y).m := by
  have bound := Entry.Arithmetic.Multiply.upper (singleValid l) (singleValid r)
  rw [BitVec.toNat_mul,left,right]
  exact Nat.mod_eq_of_lt bound

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
