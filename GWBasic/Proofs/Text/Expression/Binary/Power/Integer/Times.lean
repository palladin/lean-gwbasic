import GWBasic.Proofs.Text.Expression.Binary.Power.Floating
import GWBasic.Proofs.Interactive.Division.Float

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)
open Spec (Datum Value)
open Spec.Power
open Interactive.Entry.Packed (Holds signWord)
open Spec.MBF (Magnitude)

variable {s t : CPU.State} {m u : MachineState} {pc dst : Int64} {a n i j gas need : Nat}
  {w : Spec.Workspace} {last : Nat} {k : Action.Done Datum} {p : Nat} {rs : List XReg} {neg : Bool}
  {cost : Nat} {v : Magnitude}

namespace Integer

open Spec.MBF.Product (multiply)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {e : Nat} {power : Int}

/-! Verify the integer-power code and its return through the temporary link in X8. -/

verify_text L.exponentiate .. L.exponentiate_24
verify_text L.integerPower .. L.roundedFinish_16
verify_text L.emptyProduct .. L.integerReady_24

theorem returnLink (h : At n textpc%L.roundedFinish_20 s m) (ret : CPU.returnPC s .X8 = dst)
    (gas : Nat) (valid : addressOK ImageIndex.codeSize dst) :
    ∃ u, At n dst s u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.roundedFinish_20⟩
      (ImageIndex.opcode textpc%L.roundedFinish_20) = .ok ⟨m.data,dst⟩ := by
    change @Except.ok String MachineState ⟨m.data,Int64.ofInt ((CPU.val m.data .X8).take 64).signed⟩ = _
    have vars : CPU.val m.data = s.get := h.rep.state.data.values
    rw [vars,←ret]
    simp [BitVec.take, BitVec.signed, CPU.returnPC]
    rfl
  exact ⟨_,⟨Zero.represents h.rep (h.rep.state.data.pc s.pc) rfl valid,h.area⟩,.refl _,
    Zero.internal gas h.rep act⟩

/-! A rounded product either returns to the loop or exits through the first overflow, without a subsequent multiply or reciprocal. -/

abbrev changed : List XReg := [.X0,.X8,.X14,.X17,.X19,.X20,.X21,.X22,.X23,.X30]

inductive Product (dst : Int64) (neg : Bool) : Int64 → CPU.State → Value × Bool → Prop where
  | ok {cpu v'} (held : Holds cpu v') (kind : v'.kind = .single) (positive : neg = false → v'.negative = false) :
      Product dst neg dst cpu (v',false)
  | overflow {cpu : CPU.State} (tag : cpu.get .X15 = 4) (sign : cpu.get .X23 = signWord neg) :
      Product dst neg textpc%L.powerOverflow cpu (Spec.MBF.largest .single neg,true)

def Times (n need gas : Nat) (pc dst : Int64) (s : CPU.State) (m : MachineState) (neg : Bool)
    (pair : Value × Bool) :=
  At n pc s m ∧ ∃ g ep t u, need ≤ g ∧ Frame s t changed ∧ At n ep t u ∧ CPU.PreservesUpper m.data u.data ∧
    Product dst neg ep t pair ∧
    Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u)

theorem Times.before {g : Nat} (last : Times n need g ep dst t u neg pair)
    (start : At n pc s m) (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data)
    (eq : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u))
    (sub : rs ⊆ changed := by decide) : Times n need gas pc dst s m neg pair := by
  obtain ⟨_,j,ep',v,w,le,ft,out,k,h,e⟩ := last
  exact ⟨start,_,_,_,_,le,(fr.weaken sub).trans ft,out,upper.trans k,h,eq.trans e⟩

theorem Times.path (h : At n pc s m) (fr : Frame s t rs) (p : Path cost pc s ep t)
    (last : Product dst neg ep t pair) (enough : need+cost ≤ gas)
    (sub : rs ⊆ changed := by decide) : Times n need gas pc dst s m neg pair := by
  obtain ⟨i,rfl⟩ := splitGas gas cost
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk p i
  exact ⟨h,_,_,_,_,by omega,fr.weaken sub,hu,k,last,eq⟩

theorem empty (h : At n textpc%L.emptyProduct s m) (tag : s.get .X15 = 4)
    (ret : CPU.returnPC s .X30 = dst) (enough : need+4 ≤ gas) :
    Times n need gas textpc%L.emptyProduct dst s m neg (Spec.MBF.finish .single neg ⟨0,0⟩) := by
  have p := steps% L.emptyProduct .. L.emptyProduct_12 from s
  simp only [CPU.returnPC,get_put,reduceCtorEq,ite_false] at p
  unfold CPU.returnPC at ret
  rw [ret] at p
  have z : Spec.MBF.finish .single neg ⟨0,0⟩ = (Value.zero .single,false) := by cases neg <;> rfl
  rw [z]
  apply Times.path h (rs := changed) _ p (.ok _ rfl (fun _ => rfl)) enough
  · keep_registers
  exact ⟨by simp [get_put];rfl,by simp [get_put];exact tag,by simp [get_put];rfl,by simp [get_put];rfl⟩

end Integer
end GWBasic.Proofs.Text.Expression.Binary.Power
