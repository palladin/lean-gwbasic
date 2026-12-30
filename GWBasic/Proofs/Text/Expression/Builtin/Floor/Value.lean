import GWBasic.Proofs.Text.Expression.Builtin.Floor.Exact
import GWBasic.Proofs.Text.Expression.Builtin.Unary
import GWBasic.Proofs.Text.Expression.Steps
import GWBasic.Proofs.Text.Expression.Scanned

/-! The returned registers must hold either the original value or the correctly packed integral magnitude. -/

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

end GWBasic.Proofs.Text.Expression.Builtin.Floor
