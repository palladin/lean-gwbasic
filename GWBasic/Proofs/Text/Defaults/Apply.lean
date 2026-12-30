import GWBasic.Proofs.Text.Defaults.Fill

/-! Enter the byte loop with the inclusive bounds decoded from the command. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Control.Path

variable {i j need : Nat}

def letter (i : Nat) := Char.ofNat (65+i)

theorem code (hi : i < 26) : (letter i).toNat = 65+i := by
  have every : ∀ i : Fin 26, (letter i).toNat = 65+i.val := by decide +kernel
  exact every ⟨i,hi⟩

abbrev setRange (env : Runtime) (a b : Char) :=
  {env with toEnvironment := Spec.Session.setDoubles env a b}

theorem fill_eq (le : i ≤ j) (hj : j < 26) :
    fill env i (j-i+1) = setRange env (letter i) (letter j) := by
  unfold setRange Spec.Session.setDoubles
  rw [code (by omega),code hj,show 65+j+1-(65+i) = j-i+1 by omega]
  rfl

theorem runRange (h : At w env shadow r loc lines last xs textpc%L.defRange s m)
    (tail : Tail r xs) (idx : s.get .X3 = .ofNat 64 i) (high : s.get .X5 = .ofNat 64 j)
    (le : i ≤ j) (hj : j < 26) (budget : need+106 ≤ gas) :
    ∃ k t u, need ≤ k ∧
      At w (setRange env (letter i) (letter j)) shadow r loc lines last xs
        textpc%L.defLetter_16 t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal k (.running none u) := by
  obtain ⟨k,rfl⟩ := splitGas gas ((j-i+1)*4+2)
  let a := s.put .X19 (s.get .X25 + 912)
  let t := a.put .X0 8
  have fr : Frame s t [.X19,.X0] := (Frame.refl.put (by decide)).put (by decide)
  have path : exec 2 textpc%L.defRange s = exec 0 textpc%L.defLetter t := by
    rw [more (textstep%L.defRange s),more (textstep%L.defRange_4 a)]
  have it : Iter t i j := by
    refine ⟨?_,?_,(fr.reg _ (by decide)).trans idx,(fr.reg _ (by decide)).trans high⟩
    · have zero : s.get .X25 = 0 := h.live.here.rep.safe.base
      simp [t,a,get_put,zero]
    · simp [t,get_put]
  obtain ⟨b,now,same⟩ := reach h.live fr path (k+(j-i+1)*4)
  have entry : At w env shadow r loc lines last xs textpc%L.defLetter t b :=
    ⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩
  obtain ⟨v,u,done,eq⟩ := loop entry tail it hj (j-i) (by omega) k
  rw [fill_eq le hj] at done
  rw [←Nat.add_assoc,same,eq]
  exact ⟨k,v,u,by omega,done,rfl⟩


end GWBasic.Proofs.Text.Defaults
