import GWBasic.Proofs.Text.Expression.Builtin.Floor.Value

/-! The shift amount is strictly below 64. Shifting the quotient back detects precisely the discarded fractional bits. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Interactive.Entry.Packed (Normal Storable storable_unpack)

variable {p : Precision} {x : Magnitude} {neg : Bool} {j k n bits : Nat}

open Core AArch64 Interactive
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState XReg)
open Temps (At)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}

verify_text L.floorShift .. L.floorShift_40

abbrev regs : List XReg := [.X0,.X19,.X20]

inductive Exit (p : Precision) (x : Magnitude) (neg : Bool) : Int64 → CPU.State → Prop
  | direct {t : CPU.State} (r : Registers p (rounded p x neg) neg t) : Exit p x neg textpc%L.functionDone t
  | pack {t : CPU.State} (r : Registers p x neg t) (hi : x.e < scale p) (val : (t.get .X19).toNat = whole p x neg) :
      Exit p x neg textpc%L.floorPack t
  | small {t : CPU.State} (r : Registers p x neg t) (lo : x.e < 129) : Exit p x neg textpc%L.floorSmall t

def Route (p : Precision) (x : Magnitude) (neg : Bool) (bound : Nat) (pc : Int64) (s : CPU.State) :=
  ∃ dst t, Frame s t regs ∧ Exit p x neg dst t ∧ Path bound pc s dst t

theorem upto (h : Data p x neg) (r : Registers p x neg s) :
    (s.get .X14).toNat = x.e.toNat := by
  have := h.exponent
  rw [r.number.exponent,BitVec.toNat_ofInt];omega

theorem move (h : Data p x neg) (r : Registers p x neg s) (lo : 129 ≤ x.e) (hi : x.e < scale p)
    (value : (s.get .X20).toNat = scale p) :
    ∃ t, Frame s t regs ∧ (t.get .X20).toNat = shift p x ∧
      (t.get .X19).toNat = x.m / 2^shift p x ∧
      Path 2 textpc%L.floorShift_16 s textpc%L.floorShift_24 t := by
  have run := steps% L.floorShift_16 .. L.floorShift_20 from s
  have size := (shift_range lo hi).2.2
  have expo := upto h r
  let q := s.put .X20 (s.get .X20 - (s.get .X14 <<< 0))
  have sub : (q.get .X20).toNat = shift p x := by
    unfold q
    rw [get_put,ite_eq_left rfl,BitVec.shiftLeft_zero,BitVec.toNat_sub,value,expo,shift]
    unfold scale at *
    cases p <;> simp only [Precision.width] at * <;> omega
  refine ⟨_,?_,?_,?_,run⟩
  · keep_registers
  · rw [get_put,ite_eq_right (by decide)];exact sub
  · change ((q.put .X19 (q.get .X17 >>> ((q.get .X20).toNat % 64))).get .X19).toNat = _
    rw [get_put,ite_eq_left rfl,BitVec.toNat_ushiftRight,sub,Nat.mod_eq_of_lt size,
      show q.get .X17 = s.get .X17 by simp [q,get_put],r.number.mantissa,Nat.shiftRight_eq_div_pow]

theorem compare (h : Data p x neg) (r : Registers p x neg s) (lo : 129 ≤ x.e) (hi : x.e < scale p)
    (byBits : (s.get .X20).toNat = shift p x) (q : (s.get .X19).toNat = x.m / 2^shift p x) :
    ∃ t, Frame s t [.X0] ∧ Path 3 textpc%L.floorShift_28 s
      (if x.m % 2^shift p x = 0 then textpc%L.functionDone else textpc%L.floorShift_40) t := by
  have run := steps% L.floorShift_28 .. L.floorShift_36 from s
  have size := (shift_range lo hi).2.2
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,beq_iff_eq,
    ←BitVec.toNat_inj,BitVec.toNat_shiftLeft,byBits,Nat.mod_eq_of_lt size,q,r.number.mantissa,
    Nat.shiftLeft_eq,test h] at run
  exact ⟨_,by keep_registers,run⟩

end GWBasic.Proofs.Text.Expression.Builtin.Floor
