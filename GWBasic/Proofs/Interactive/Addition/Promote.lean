import GWBasic.Proofs.Interactive.Addition.Operands
import GWBasic.Proofs.Interactive.Addition.Order

/-! Calls to the existing conversion routine only preserve or widen the input precision. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {v : Value} {op : UInt8}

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
def tagged (op : UInt8) (negative : Bool) : Word :=
  signWord negative + (CPU.widen op <<< (1:Nat))

structure Waiting (s : CPU.State) (v : Value) (op : UInt8) : Prop where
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

theorem unpackTag : ∀ (op : UInt8) (neg : Bool),
    tagged op neg / 2 = CPU.widen op ∧
    tagged op neg - ((tagged op neg / 2) <<< (1:Nat)) = signWord neg := by
  decide +kernel

theorem restored (sg : s.get .X23 = signWord v.negative) (len : s.get .X15 = width v.kind)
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
      Frame s t swapRegs ∧ Holds t v ∧ t.get .X5 = CPU.widen op ∧ Second t x neg := by
  scan_pc L.sumPromote_4 .. L.sumPromote_52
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

verify_pc L.sumFloat .. L.sumFloat_24

private theorem double (kind : NumericType) : width kind = 8#64 ↔ kind = .double := by
  cases kind <;> decide

theorem choose {l r : Value} (left : Holds s l) (right : Other s r) (oper : s.get .X8 = CPU.widen op)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.sumFloat s = exec g pc%L.sumPromote t ∧
      Frame s t [.X3,.X8] ∧ Waiting t r op ∧ t.get .X8 = width (dest (precision l.kind r.kind)) := by
  have next {g t} (lo : gas ≤ g) (fr : Frame s t [.X3,.X8])
      (val : t.get .X3 = tagged op r.negative)
      (code : t.get .X8 = width (dest (precision l.kind r.kind))) :
      ∃ g' t', gas ≤ g' ∧ exec g pc%L.sumPromote t = exec g' pc%L.sumPromote t' ∧
        Frame s t' [.X3,.X8] ∧ Waiting t' r op ∧ t'.get .X8 = width (dest (precision l.kind r.kind)) :=
    ⟨g,t,lo,rfl,fr,⟨val,(fr.reg _ (by decide)).trans right.code,
      fun ne => (fr.reg _ (by decide)).trans (right.expo ne),
      by rw [fr.reg _ (by decide),right.man]⟩,code⟩
  scan_pc L.sumFloat .. L.sumFloat_12
  by_cases wide : l.kind = .double
  · rw [ite_eq_left (by simp [compared_eq,get_put,left.width_eq,double,wide])]
    refine next (by omega) ?_ ?_ ?_
    · keep_registers
    · simp [get_put,get_compared,oper,right.sign,tagged]
    · simp [get_put,get_compared,precision,wide]; rfl
  rw [ite_eq_right (by simp [compared_eq,get_put,left.width_eq,double,wide])]
  scan_pc L.sumFloat_16 .. L.sumFloat_20
  by_cases other : r.kind = .double
  · rw [ite_eq_left (by simp [compared_eq,get_put,get_compared,right.code,double,other])]
    refine next (by omega) ?_ ?_ ?_
    · keep_registers
    · simp [get_put,get_compared,oper,right.sign,tagged]
    · simp [get_put,get_compared,precision,other]; rfl
  rw [ite_eq_right (by simp [compared_eq,get_put,get_compared,right.code,double,other]),
    more (step%L.sumFloat_24 _)]
  refine next (by omega) ?_ ?_ ?_
  · keep_registers
  · simp [get_put,get_compared,oper,right.sign,tagged]
  · simp [get_put,precision,wide,other]; rfl


structure Pair (s : CPU.State) (p : Precision) (l r : Value) (op : UInt8) : Prop where
  tag : s.get .X5 = CPU.widen op
  left : Second s (magnitude (promote p l)) (promote p l).negative
  right : Number p (magnitude (promote p r)) s
  sign : s.get .X23 = signWord (promote p r).negative
  first : Storable p (magnitude (promote p l))
  second : Storable p (magnitude (promote p r))

theorem promotePair {l r : Value} (left : Holds s l) (right : Waiting s r op)
    (target : s.get .X8 = width (dest p)) (a : Fits p l) (b : Fits p r)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+717) pc%L.sumPromote s = exec g pc%L.sumPromote_60 t ∧
      Frame s t regs ∧ Pair t p l r op := by
  let j := gas+365
  obtain ⟨g,u,fuel,run,fr,out,kind⟩ := promoteCall left target a pc%L.sumPromote_4 j
  obtain ⟨num,ok⟩ := number out kind
  obtain ⟨k,rfl⟩ := splitGas g 13
  obtain ⟨t,load,ft,val,oper,save⟩ := loadRight num out.1 (right.frame fr) k
  obtain ⟨i,rfl⟩ := splitGas k 352
  obtain ⟨g,w,fuel',run',fw,out',kind'⟩ := promoteCall val
    ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans target)) b pc%L.sumPromote_60 i
  obtain ⟨num',ok'⟩ := number out' kind'
  rw [more (step%L.sumPromote _)]
  change ∃ g u, gas ≤ g ∧ exec (j+351) pc%L.convert (s.put .X30 (Int64.toUInt64 pc%L.sumPromote_4).toBitVec) = exec g pc%L.sumPromote_60 u ∧ _
  rw [run,load,more (step%L.sumPromote_56 _)]
  change ∃ g u, gas ≤ g ∧ exec (i+351) pc%L.convert (t.put .X30 (Int64.toUInt64 pc%L.sumPromote_60).toBitVec) = exec g pc%L.sumPromote_60 u ∧ _
  rw [run']

  have frame : Frame s w regs := (fr.weaken (by decide)).trans
    ((ft.weaken (by decide)).trans (fw.weaken (by decide)))
  have lhs : Second w (magnitude (promote p l)) (promote p l).negative :=
    ⟨(fw.reg _ (by decide)).trans save.sign,(fw.reg _ (by decide)).trans save.expo,
      by rw [fw.reg _ (by decide),save.man]⟩
  exact ⟨g,w,by omega,rfl,frame,(fw.reg _ (by decide)).trans oper,
    lhs,num',out'.1,ok,ok'⟩

theorem operands {l r : Value} (left : Holds s l) (right : Other s r)
    (oper : s.get .X8 = CPU.widen op) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+724) pc%L.sumFloat s = exec g pc%L.sumPromote_60 t ∧
      Frame s t regs ∧ Pair t (precision l.kind r.kind) l r op := by
  obtain ⟨j,t,fuel,run,fr,val,target⟩ := choose left right oper (gas+717)
  obtain ⟨k,rfl⟩ := splitGas j 717
  have fit₁ : Fits (precision l.kind r.kind) l := by intro h; simp [precision,h]
  have fit₂ : Fits (precision l.kind r.kind) r := by intro h; simp [precision,h]
  obtain ⟨g,u,lo,step,ft,pair⟩ := promotePair (left.frame fr) val target fit₁ fit₂ k
  exact ⟨g,u,by omega,run.trans step,(fr.weaken (by decide)).trans ft,pair⟩

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
