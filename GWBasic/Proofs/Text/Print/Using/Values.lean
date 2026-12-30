import GWBasic.Proofs.Text.Print.Using.Next

/-! Every numeric expression prints a field with its margins. A string raises type mismatch before writing any part of that item. -/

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


theorem emit (ih : Values P steps)
    (h : View w env shadow r loc lines stop n xs textpc%L.usingItem_12 s m)
    (res : Resident pat n m.data) (val : Holds s v) (fit : (args xs).length ≤ steps.length)
    (enough : cost xs + 89044 ≤ gas) :
    Matches (Related P) (number env.width pat.fmt loc
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest xs)))
      raw (args xs) env (env.state w pending) v)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4512
  obtain ⟨l,a,b,lo,fa,num,small,ha,kb,eb⟩ := renderValue h.machine val pat.fractional pat.whole h.stack
    (res.read _ _ (by simp [Pattern.slots])) (res.read _ _ (by simp [Pattern.slots])) j
  have ready := h.preserved fa ha kb
  obtain ⟨i,rfl⟩ := splitGas l 24528
  obtain ⟨g,t,u,low,last,kept,eu⟩ := printField ready (res.keep kb) num small i
  rw [eb,eu,number,row]
  exact Entry.output_match _ (Entry.output_match _ (continueList (raw:=raw) ih last kept fit (by omega)))

theorem dispatchValue {x : Datum} (ih : Values P steps)
    (h : View w env shadow r loc lines stop n xs textpc%L.usingItem_4 s m)
    (res : Resident pat n m.data) (val : Expression.Returned s m.data x)
    (fit : (args xs).length ≤ steps.length) (enough : cost xs + 99959 ≤ gas) :
    Matches (Related P) (operand env.width pat.fmt loc
      (next w env.width pat.fmt steps loc (Evaluation.resume loc lines (rest xs)))
      raw env (env.state w pending) (x,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let a := compared s .X15 1
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.usingItem_4 _) (j+1)
  obtain ⟨u,last,k,eq⟩ := hb.step (textstep%L.usingItem_8 a) j
  have fr : Frame s a [] := Frame.refl.cmp
  have ready := h.move fr last (kb.trans k)
  rw [eb,eq]
  cases val with
  | num held =>
    have no : ¬ a.equal = true := by
      simp only [a,compared_eq,held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right no] at ready
    exact emit (raw:=raw) ih ready (res.keep (kb.trans k)) (held.frame fr) fit (by omega)
  | str tag slot =>
    rw [ite_eq_left (show a.equal = true by simp [a,compared_eq,tag])] at ready
    have := Print.base (xs:=xs)
    exact ready.active.fail Control.Repair.correction .typeMismatch pending (by omega)

theorem valuesCorrect (steps : List Nat) : Values P steps := by
  induction steps with
  | nil =>
    intro w env shadow r loc lines stop n xs s m gas pat h res fit
    exact (Nat.not_lt_zero _ fit).elim
  | cons i steps ih =>
    intro w env shadow r loc lines stop n xs s m gas pat h res fit pending enough
    rw [step,read]
    apply readItem h res pending _ enough
    intro e ys t u count d g used ready kept val wide pay
    rw [←wide,←used.next]
    exact dispatchValue ih ready kept val (by rw [List.length_cons] at fit;have := used.shorter;omega) pay

end GWBasic.Proofs.Text.Print.Using
