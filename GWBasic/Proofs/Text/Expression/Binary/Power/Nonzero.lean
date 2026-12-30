import GWBasic.Proofs.Text.Expression.Binary.Power.Split

/-! Initialize the power accumulator and normalize the saved base. The low bit of the whole exponent selects the output sign. -/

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


theorem lowSign (neg : Bool) (x : Word) (k : Nat) (eq : x.toNat % 2 = k % 2) :
    signWord neg &&& x = signWord (neg && k % 2 == 1) := by
  cases neg
  · simp [signWord]
  rw [←BitVec.toNat_inj,BitVec.toNat_and]
  change 1 &&& x.toNat = _
  rw [Nat.and_comm,Nat.and_one_is_mod,eq]
  by_cases odd : k%2=1
  · simp [signWord,odd]
  · simp [signWord,show k%2=0 by omega]

theorem unbiased (e : Int) : BitVec.ofInt 64 e - 129 = BitVec.ofInt 64 (e - 129) := by
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
  rfl

theorem initial (h : At n textpc%L.nonzeroBase s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (ok : Storable .single (magnitude x)) (nz : (magnitude x).m ≠ 0)
    (valid : Storable .single (magnitude y)) (pos : (magnitude y).m ≠ 0)
    (mant : (s.get .X17).toNat = (magnitude x).m) (expo : s.get .X14 = .ofInt 64 (magnitude x).e)
    (sign : s.get .X23 = signWord x.negative) (count : (s.get .X7).toNat = clipped (magnitude y))
    (bits : (s.get .X3).toNat = lowBits (magnitude y))
    (flag : Slot m.data (p+24) (signWord y.negative)) (enough : need+24567 ≤ gas) :
    Run n p need gas textpc%L.nonzeroBase s m
      (answer (factorOf (magnitude x)) (clipped (magnitude y)) (lowBits (magnitude y))
        (x.negative && natural (magnitude y) % 2 == 1) y.negative) := by
  obtain ⟨i,rfl⟩ := splitGas gas 7
  have fit := factorFit ok nz
  have manEq : s.get .X17 <<< (32 : Nat) = man (factorOf (magnitude x)) := by
    rw [←BitVec.toNat_inj,fit.normal.word,BitVec.toNat_shiftLeft,mant,
      Nat.mod_eq_of_lt (show (magnitude x).m <<< 32 < 2^64 from fit.normal.2)]
    rfl
  have expEq : s.get .X14 - 129 = exp (factorOf (magnitude x)) := by
    rw [expo,unbiased];rfl
  have sg := lowSign x.negative (s.get .X7) (natural (magnitude y)) (by rw [count,parity valid pos])
  let t := (((((s.put .X23 (signWord (x.negative && natural (magnitude y) % 2 == 1))).put .X16 1).put
    .X16 (1 <<< (63:Nat))).put .X8 0).put .X17 (man (factorOf (magnitude x)))).put .X14 (exp (factorOf (magnitude x)))
  have f : Frame s t [.X23,.X16,.X8,.X17,.X14] := by unfold t;keep_registers
  have work : Path 6 textpc%L.nonzeroBase s textpc%L.nonzeroBase_24 t := by
    have q := steps% L.nonzeroBase .. L.nonzeroBase_20 from s
    simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,sign,sg,manEq,expEq] at q
    exact q
  obtain ⟨g,b,le,hb,k,eq⟩ := h.walk work (i+1)
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨u,last,sp',mem,l,r,keep,eq'⟩ := Calls.store hb (sp.keep k) .X17 .X14 0
    (cap := p+32) (by omega) hi j
  have rhs : Factor t (factorOf (magnitude x)) := by constructor <;> simp [t,get_put]
  have init : Acc t ⟨2^63,0⟩ := by constructor <;> simp [t,get_put,man,exp]
  rw [rhs.m] at l
  rw [rhs.e] at r
  have inv := keep _ _ hi (by omega) (flag.keep hi k (by have := sp.lower;omega))
  exact (loops last sp' hi fit (clip_le _) (bits_lt _) init rhs
    (by rw [f.reg _ (by decide),count]) (by rw [f.reg _ (by decide),bits])
    (neg := x.negative && natural (magnitude y) % 2 == 1) (by simp [t,get_put])
    inv l r (need := need) (gas := j) (by omega)).before h f ((Calls.Preserved.upper k).trans mem) (eq.trans eq')

end GWBasic.Proofs.Text.Expression.Binary.Power
