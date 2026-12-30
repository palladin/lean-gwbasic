import GWBasic.Proofs.Text.Expression.Binary.Power.Scale
import GWBasic.Proofs.Interactive.Addition.Result

/-! The five common exits of a power operation, before any warning or error is emitted. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}

open Core AArch64 Interactive
open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry (Frame compared get_put get_compared compared_eq compared_ge compared_lt tested_eq get_tested splitGas)
open Kraken.AArch64 (XReg)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {u v : Word} {rs : List XReg}

open Spec.MBF (Magnitude largest)
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
variable {neg : Bool}

open Interactive.Entry.Arithmetic (regs)
variable {ans : Evaluation Value}


inductive Exit : Int64 → CPU.State → Evaluation Value → Prop where
  | ok {z val} (h : Holds z val) : Exit textpc%L.atomReady z (.ok val)
  | zero {z : CPU.State} (tag : z.get .X15 = 4) : Exit textpc%L.sumZero z (.ok (.zero .single))
  | warn {z : CPU.State} {sg} (tag : z.get .X15 = 4) (sign : z.get .X23 = signWord sg) :
      Exit textpc%L.powerOverflow z (.overflow (.ok (largest .single sg)))
  | divide {z : CPU.State} (tag : z.get .X15 = 4) (sign : z.get .X3 = 0) :
      Exit textpc%L.divideByZero z (Spec.divZero .single false)
  | illegal {z} : Exit textpc%L.illegal z (.error .illegal)

def Concludes (cost : Nat) (pc : Int64) (s : CPU.State) (ans : Evaluation Value) : Prop :=
  ∃ dst t, Frame s t regs ∧ Path cost pc s dst t ∧ Exit dst t ans

theorem Concludes.before {total : Nat} (h : Concludes a dst t ans)
    (fr : Frame s t rs) (p : Path b pc s dst t) (bound : b+a ≤ total)
    (sub : rs ⊆ regs := by decide) : Concludes total pc s ans := by
  obtain ⟨endPC,u,ft,q,final⟩ := h
  exact ⟨_,_,(fr.weaken sub).trans ft,(p.add q).extend bound,final⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
