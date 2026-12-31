import GWBasic.Proofs.Text.Expression.Builtin.Floor.Exact
import GWBasic.Proofs.Text.Expression.Builtin.Unary
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Text.Expression.Scanned

namespace GWBasic.Proofs.Text.Expression.Builtin.Floor

open Spec (Value)
open Spec.MBF
open Interactive.Entry
open Core AArch64 Interactive
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState XReg)

variable {p : Precision} {x : Magnitude} {neg : Bool} {k bits : Nat} {s t : CPU.State}
  {pc dst : Int64} {m : MachineState} {rs : List XReg}

/-! The returned registers must hold either the original value or the correctly packed integral magnitude. -/

structure Registers (p : Precision) (x : Magnitude) (neg : Bool) (s : CPU.State) : Prop where
  number : Packed.Number p x s
  sign : s.get .X23 = signWord neg

theorem Registers.keep (h : Registers p x neg s) (fr : Frame s t rs)
    (fixed : ∀ r ∈ [XReg.X23,.X15,.X14,.X17], r ∉ rs := by decide) : Registers p x neg t :=
  ⟨h.number.frame fr (fun _ m => fixed _ (List.mem_cons_of_mem _ m)),
    (fr.reg _ (fixed _ List.mem_cons_self)).trans h.sign⟩

theorem spec {v : Value} (flt : v.kind ≠ .integer)
    (regs : Registers (precision v.kind v.kind)
      (rounded (precision v.kind v.kind) (magnitude v) v.negative) v.negative s) :
    Holds s v.floor := by
  let p := precision v.kind v.kind
  let x := magnitude v
  have data : Data p x v.negative := by
    cases v with
    | integer => contradiction
    | single f => exact unpacked (p := .single) (bits := f.bits.toNat) f.bits.toNat_lt
    | double f => exact unpacked (p := .double) (bits := f.bits.toNat) f.bits.toNat_lt
  have rule : v.floor = if x.e ≥ 128 + (p.width : Int) then v else
      Spec.MBF.pack p v.negative (fromNat p (whole p x v.negative)) := by
    cases v with
    | integer => contradiction
    | single f | double f =>
      simp only [Value.floor,Id.run,p,x,whole,shift]
      split <;> rfl
  change Registers p (rounded p x v.negative) v.negative s at regs
  rw [rule]
  by_cases large : x.e ≥ 128 + (p.width : Int)
  · rw [ite_eq_left large]
    rw [rounded,ite_eq_left large] at regs
    cases v with
    | integer => contradiction
    | single f | double f => exact ⟨regs.sign,regs.number⟩
  rw [ite_eq_right large]
  have ok := data.result
  rw [rounded,ite_eq_right large] at regs ok
  exact Conversion.packHolds regs.number ok.ok ok.aligned ok.zero regs.sign

theorem tiny (h : Data p x neg) (small : x.e < 129) :
    whole p x neg = (signWord neg).toNat := by
  have le : p.width + 8 ≤ shift p x := by unfold shift;omega
  have fit : x.m < 2 ^ shift p x := Nat.lt_of_lt_of_le h.upper (Nat.pow_le_pow_right (by decide) le)
  simp only [whole,Nat.div_eq_of_lt fit,Nat.mod_eq_of_lt fit,Nat.zero_add]
  cases neg
  · rfl
  · have nz : x.m ≠ 0 := fun eq => nomatch h.zero eq
    simp [nz,signWord]

theorem test (h : Data p x neg) :
    (x.m / 2^k * 2^k) % 2^64 = x.m ↔ x.m % 2^k = 0 := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) h.fits)]
  have sum := Nat.mod_add_div x.m (2^k)
  rw [Nat.mul_comm] at sum
  omega

/-! The shift amount is strictly below 64. Shifting the quotient back detects precisely the discarded fractional bits. -/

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
