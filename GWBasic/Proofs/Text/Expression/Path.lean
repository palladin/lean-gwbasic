import GWBasic.Proofs.Text.Expression.Next

/-! Bounded instruction paths used between expression branches.
Composition adds the bounds. Running a path charges its exact length. -/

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

open Temps (At)
open Control.Path (exec more exactSteps)
open Interactive.Entry hiding exec more


def Path (cost : Nat) (pc : Int64) (s : CPU.State) (dst : Int64) (t : CPU.State) : Prop :=
  ∃ k, k ≤ cost ∧ ∀ g, exec (g+k) pc s = exec g dst t

namespace Path

theorem refl : Path n pc s pc s := ⟨0,Nat.zero_le _,fun _ => rfl⟩

theorem step (h : Block.atInstruction pc s = .ok (.internal,located dst t))
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) : Path 1 pc s dst t :=
  ⟨1,by decide,fun _ => more h (by simp [Control.Path.region,ordinary])⟩

theorem add {next : Int64} {v : CPU.State}
    (h : Path n pc s dst t) (after : Path a dst t next v) : Path (n+a) pc s next v := by
  obtain ⟨i,hi,first⟩ := h
  obtain ⟨j,hj,second⟩ := after
  exact ⟨j+i,by omega,fun g => by rw [←Nat.add_assoc,first,second]⟩

theorem extend (h : Path n pc s dst t) (le : n ≤ a) : Path a pc s dst t :=
  h.imp fun _ k => ⟨Nat.le_trans k.1 le,k.2⟩

theorem test {reg : XReg} {cs : List Test.Case} (checks : Test.Checks exec reg dst pc cs) (s : CPU.State) :
    ∃ t, Frame s t [] ∧ Path (cs.length*2) pc s (Test.select dst (s.get reg) cs) t := by
  induction checks generalizing s with
  | nil => exact ⟨s,.refl,.refl⟩
  | @cons c cs pc next pair tail ih =>
    rw [List.length_cons,Nat.succ_mul,Test.select]
    split
    · rename_i yes
      exact ⟨_,Frame.refl.cmp,2,by omega,fun g => by rw [pair g s,ite_eq_left yes]⟩
    · rename_i no
      obtain ⟨t,fr,k,le,path⟩ := ih (compared s reg c.rhs)
      exact ⟨t,Frame.refl.cmp.trans fr,k+2,by omega,
        fun g => by rw [←Nat.add_assoc,pair,ite_eq_right no,path];rfl⟩

end Path

theorem Temps.At.walk {cost : Nat} (h : At n pc s m) (path : Path cost pc s dst t)
    (gas : Nat) :
    ∃ g u, gas ≤ g ∧ At n dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+cost) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨i,le,steps⟩ := path
  obtain ⟨u,last,kept,eq⟩ := h.path (steps 0) (gas+cost-i)
  rw [show gas+cost-i+(0+i) = gas+cost by omega] at eq
  exact ⟨_,u,by omega,last,kept,eq⟩


end GWBasic.Proofs.Text.Expression
