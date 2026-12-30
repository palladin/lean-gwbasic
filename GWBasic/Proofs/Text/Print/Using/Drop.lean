import GWBasic.Proofs.Text.Print.Using.Shift

/-! Discard exactly the required number of digits. Only the final remainder controls the round-up. -/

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


theorem roundLast (q : s.get .X17 = .ofNat 64 (z/10)) (r : s.get .X0 = .ofNat 64 (z%10))
    (endAt : s.get .X16 = negative 0) :
    ∃ t, Frame s t dropRegs ∧ Path 4 textpc%L.dropPlace_20 s textpc%L.renderField t ∧
      t.get .X17 = .ofNat 64 (discard z 1) ∧ t.get .X16 = 0 := by
  let a := compared s .X0 5
  have cmp : (!a.ge) = true ↔ z%10 < 5 := by
    rw [compared_ge,r,Bool.not_eq_true',decide_eq_false_iff_not]
    exact (not_congr (Entry.Store.ofNat_ge (x:=5) (y:=z%10) (by decide) (by omega))).trans (by omega)
  have f : Frame s a [] := Frame.refl.cmp
  have path := steps% L.dropPlace_20 .. L.dropPlace_24 from s
  rw [lastDigit]
  by_cases lt : z%10 < 5
  · rw [ite_eq_left (cmp.mpr lt)] at path
    rw [ite_eq_left lt]
    exact ⟨a,f.weaken (by decide),path.extend (by decide),(f.reg _ (by decide)).trans q,
      (f.reg _ (by decide)).trans endAt⟩
  rw [ite_eq_right (mt cmp.mp lt)] at path
  rw [ite_eq_right lt]
  let t := a.put .X17 (a.get .X17+1)
  have ft : Frame s t [.X17] := Frame.refl.cmp.put (by decide)
  refine ⟨t,ft.weaken (by decide),path.add (steps% L.dropPlace_28 .. L.dropPlace_32 from a),
    ?_,(ft.reg _ (by decide)).trans endAt⟩
  simp [t,get_put,f.reg .X17 (by decide),q,BitVec.ofNat_add]

theorem discardSmall (z k : Nat) : discard z k ≤ z := by
  induction k generalizing z with
  | zero => simp [discard]
  | succ k ih =>
    cases k with
    | zero => rw [lastDigit];split <;> omega
    | succ k =>
      rw [dropDigit]
      exact Nat.le_trans (ih _) (Nat.div_le_self _ _)

theorem drop (ten : s.get .X5 = 10) (val : s.get .X17 = .ofNat 64 z)
    (small : z ≤ 10^16) (shift : s.get .X16 = negative (k+1)) (enough : k < 80) :
    ∃ t, Frame s t dropRegs ∧ Path (5*(k+1)+4) textpc%L.dropPlace s textpc%L.renderField t ∧
      t.get .X17 = .ofNat 64 (discard z (k+1)) ∧ t.get .X16 = 0 := by
  induction k generalizing s z with
  | zero =>
    obtain ⟨a,f,path,q,r,endAt⟩ := once ten val small shift enough
    rw [ite_eq_left rfl] at path
    obtain ⟨t,fr,run,out,last⟩ := roundLast q r endAt
    exact ⟨t,f.trans fr,path.add run,out,last⟩
  | succ k ih =>
    obtain ⟨a,f,path,q,_,ex⟩ := once ten val small shift enough
    rw [ite_eq_right (by omega)] at path
    obtain ⟨t,fr,run,out,last⟩ := ih ((f.reg _ (by decide)).trans ten) q (by omega) ex (by omega)
    rw [dropDigit]
    exact ⟨t,f.trans fr,(path.add run).extend (by omega),out,last⟩

end GWBasic.Proofs.Text.Print.Using
