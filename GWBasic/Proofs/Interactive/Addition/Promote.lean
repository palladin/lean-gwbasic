import GWBasic.Proofs.Interactive.Addition.Operands
import GWBasic.Proofs.Interactive.Addition.Order

/-! Calls to the existing conversion routine only preserve or widen the input precision. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add Packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {v : Value} {op : BinaryOp}

def Fits (p : Precision) (v : Value) := v.kind = .double → p = .double

private theorem coerce (ok : Fits p v) :
    v.coerceTo (dest p) = .ok (promote p v) ∧ (promote p v).kind = dest p := by
  cases v <;> cases p <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (by cases ok rfl)

theorem number (h : Holds s v) (kind : v.kind = dest p) :
    Number p (magnitude v) s ∧ Storable p (magnitude v) := by
  cases v with
  | integer => cases p <;> contradiction
  | single f =>
    cases p with
    | single => exact ⟨h.2,storable_unpack _ _ f.bits.toNat_lt⟩
    | double => contradiction
  | double f =>
    cases p with
    | single => contradiction
    | double => exact ⟨h.2,storable_unpack _ _ f.bits.toNat_lt⟩

abbrev convRegs := XReg.X30 :: Conversion.regs

theorem promoteCall (h : Holds s v) (target : s.get .X8 = width (dest p))
    (ok : Fits p v) (pc : Int64) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+351) pc%L.convert (s.put .X30 pc.toUInt64.toBitVec) =
      exec g pc t ∧ Frame s t convRegs ∧ Holds t (promote p v) ∧ (promote p v).kind = dest p := by
  let a := s.put .X30 pc.toUInt64.toBitVec
  have link : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,addr,fuel,run,fr,out⟩ := Conversion.convert (h.frame link)
    ((link.reg _ (by decide)).trans target) gas
  obtain ⟨val,kind⟩ := coerce ok
  rw [show CPU.returnPC a .X30 = pc by unfold CPU.returnPC a; rw [get_put,ite_eq_left rfl],
    val] at out
  rcases out with ⟨rfl,stage⟩ | ⟨_,bad⟩
  · cases stage with
    | ordinary holds =>
      exact ⟨g,t,fuel,run,(link.weaken (by decide)).trans (fr.weaken (by decide)),holds,kind⟩
  · contradiction

/-- Until X5 is free, the operator occupies bits above the low sign bit of X3. -/
def tagged (op : BinaryOp) (negative : Bool) : Word :=
  signWord negative + (opWord op <<< (1:Nat))

structure Waiting (s : CPU.State) (v : Value) (op : BinaryOp) : Prop where
  tag : s.get .X3 = tagged op v.negative
  code : s.get .X5 = width v.kind
  expo : v.kind ≠ .integer → s.get .X7 = .ofInt 64 (magnitude v).e
  man : (s.get .X16).toNat = significand v

theorem Waiting.frame {rs} (h : Waiting s v op) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X3,.X5,.X7,.X16], r ∉ rs := by decide) : Waiting t v op := by
  refine ⟨(fr.reg _ (keep _ (by decide))).trans h.tag, (fr.reg _ (keep _ (by decide))).trans h.code,
    fun ne => (fr.reg _ (keep _ (by decide))).trans (h.expo ne), ?_⟩
  rw [fr.reg _ (keep _ (by decide)), h.man]

verify_pc L.sumPromote .. L.sumPromote_56

private theorem unpackTag (op : BinaryOp) (neg : Bool) :
    tagged op neg / 2 = opWord op ∧
    tagged op neg - ((tagged op neg / 2) <<< (1:Nat)) = signWord neg := by
  cases op <;> cases neg <;> decide

private theorem restored (sg : s.get .X23 = signWord v.negative) (len : s.get .X15 = width v.kind)
    (exp : v.kind ≠ .integer → s.get .X14 = .ofInt 64 (magnitude v).e)
    (man : (s.get .X17).toNat = significand v) : Holds s v := by
  refine ⟨sg,?_⟩
  cases v with
  | integer => exact ⟨len,man⟩
  | single | double => exact ⟨len,exp (by intro h; cases h),man⟩

abbrev swapRegs : List XReg := [.X0,.X3,.X5,.X7,.X14,.X15,.X16,.X17,.X23]

theorem loadRight (a : Number p x s) (sg : s.get .X23 = signWord neg)
    (b : Waiting s v op) (gas : Nat) :
    ∃ t, exec (gas+13) pc%L.sumPromote_4 s = exec gas pc%L.sumPromote_56 t ∧
      Frame s t swapRegs ∧ Holds t v ∧ t.get .X5 = opWord op ∧ Second t x neg := by
  execute_pc L.sumPromote_4 .. L.sumPromote_52
  simp only [get_put,ite_true,reduceCtorEq,ite_false]
  refine ⟨_,rfl,?_,restored ?_ ?_ ?_ ?_,?_,?_,?_,?_⟩
  · keep_registers
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,b.tag]; exact (unpackTag op v.negative).2
  · simp [get_put,b.code]
  · intro ne; simp [get_put,b.expo ne]
  · simp [get_put,b.man]
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,b.tag]; exact (unpackTag op v.negative).1
  · simp [get_put,sg]
  · simp [get_put,a.exponent]
  · simp [get_put,a.mantissa]

end GWBasic.Proofs.Interactive.Entry.Arithmetic
