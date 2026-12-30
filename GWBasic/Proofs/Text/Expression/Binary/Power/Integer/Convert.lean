import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Loop

/-! Converting the base for an integer exponent has its own early overflow exit. No further iteration follows it. -/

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


open Entry.Conversion (Stage float_exponent)

theorem narrow (h : At n textpc%L.exponentiate_12 s m)
    (val : Holds s x) (width : s.get .X8 = 4) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t convScratch ∧ At n textpc%L.exponentiate_16 t u ∧
      CPU.PreservesUpper m.data u.data ∧ Stage t (x.coerceTo .single) ∧
      Console.cycle .terminal (gas+352) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,k,eq⟩ := h.step (textstep%L.exponentiate_12 s) (gas+351)
  let a := s.put .X30 textpc%L.exponentiate_16
  have f : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,pc,le,path,fr,cv⟩ := Entry.Scan.Extended.Conversion.convert
    (val.frame f) (kind := .single) ((f.reg _ (by decide)).trans width) gas
  rcases cv with ⟨ret,stage⟩ | ⟨_,bad⟩
  · have ret' : pc = textpc%L.exponentiate_16 := by rw [ret,CPU.returnPC];simp [a,get_put];rfl
    rw [ret'] at path
    obtain ⟨u,hu,k',eq'⟩ := scanned hb path
    exact ⟨_,_,_,le,(f.weaken (by decide)).trans (fr.weaken (by decide)),hu,k.trans k',stage,eq.trans eq'⟩
  · unfold Value.coerceTo at bad
    cases cv : x.convert .single <;> rw [cv] at bad <;> cases bad

theorem start {l : Int16} (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.exponentiate_16 s m)
    (single : x.kind = .single) (val : Holds s x) (rhs : Other s (.integer l))
    (enough : budget st xs+2411 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated (integer x l.toInt)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have fit := float_exponent val (by rw [val.width_eq,single];decide)
  have p := steps% L.exponentiate_16 .. L.exponentiate_20 from s
  rw [compared_ge,decide_eq_false (by rw [BitVec.le_def];exact Nat.not_le.mpr fit),
    ite_eq_right (by decide : ¬ false = true)] at p
  have q := extendStep p (textstep%L.exponentiate_24 _)
  have f : Frame s (compared s .X14 256) [] := Frame.refl.cmp
  obtain ⟨t,fr,state,num,last⟩ := enter single (val.frame f) (rhs.frame f)
  have path := q.add last
  obtain ⟨i,rfl⟩ := splitGas gas 11
  obtain ⟨g,u,le,hu,upper,eq⟩ := h.machine.walk path i
  rw [eq,←padded x l.toInt (width16 l)]
  exact loop repair 16 pending k (h.move ((f.weaken (by simp)).trans fr) hu upper) state
    (by decide) (y := seed) rfl num (by intro eq;cases eq) (by omega) cont

theorem failed {v : Value} (stage : Stage t ans) (eq : ans = .overflow (.ok v)) :
    Concludes 2 textpc%L.exponentiate_16 t ans := by
  cases stage with
  | ordinary | invalid => cases eq
  | carry c =>
    have p := steps% L.exponentiate_16 .. L.exponentiate_20 from t
    simp only [compared_ge,c.exponent,decide_eq_true_eq] at p
    rw [ite_eq_left (by decide : (256:Word) ≤ 256)] at p
    exact ⟨_,_,Frame.refl.cmp,p,.warn c.code c.sign⟩

theorem run {l : Int16} (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.exponentiate_12 s m)
    (val : Holds s x) (rhs : Other s (.integer l)) (width : s.get .X8 = 4)
    (enough : budget st xs+2763 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (evaluated (eval x (.integer l))) k) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 352
  obtain ⟨g,t,u,le,fr,hu,upper,stage,eq⟩ := narrow h.machine val width i
  have after := h.move fr hu upper
  rw [eq,eval]
  rw [Value.coerceTo] at stage
  cases cv : x.convert .single with
  | some a =>
    rw [cv] at stage
    cases stage with
    | ordinary held => exact start repair pending k after (converted_kind cv) held (rhs.frame fr) (by omega) cont
  | none =>
    rw [cv] at stage
    change Stage t (.overflow (.ok (Spec.MBF.largest .single x.negative))) at stage
    exact (failed stage rfl).run repair pending k after (by omega) cont

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
