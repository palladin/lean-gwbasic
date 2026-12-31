import GWBasic.Proofs.Text.Expression.Binary.Power.Nonzero
import GWBasic.Proofs.Interactive.Addition.Promote

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared_ge)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At)
open Spec (Datum Value Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Holds signWord Storable)
open Interactive.Entry.Scan.Extended.Arithmetic (regs)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {a n i gas need : Nat}
  {b : UInt8} {x y : Value} {r : Statement.Fragment} {k : Action.Done Datum} {p count bits : Nat}
  {base : Spec.Power.Binary} {rs : List XReg} {neg : Bool} {cost : Nat}

/-! Handle an exponent of zero, zero raised to a negative exponent, and a negative base with a fractional exponent. -/

theorem unit (h : At n textpc%L.powerOne s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (tag : s.get .X15 = 4) (enough : need+6 ≤ gas) :
    Run n p need gas textpc%L.powerOne s m (.ok (Value.fromInteger .single 1)) := by
  have path := steps% L.powerOne_4 .. L.powerOne_20 from s
  apply Run.release h sp hi (cost := 5) _ enough
  refine ⟨_,_,?_,path,.ok ?_⟩
  · keep_registers
  exact ⟨by simp [get_put];rfl,by simp [get_put];exact tag,by simp [get_put];rfl,by simp [get_put];rfl⟩

theorem invalid (h : At n textpc%L.powerIllegal s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (enough : need+2 ≤ gas) :
    Run n p need gas textpc%L.powerIllegal s m (.error .illegal) :=
  Run.release h sp hi (cost := 1) ⟨_,_,.refl,.step (textstep%L.powerIllegal_4 _),.illegal⟩ enough

theorem emptyPath (sign : s.get .X20 = signWord neg) :
    Concludes 5 textpc%L.powerBase_16 s (if neg then Spec.divZero .single false else .ok (.zero .single)) := by
  have q := steps% L.powerBase_16 .. L.powerBase_24 from s
  simp only [get_put,reduceCtorEq,ite_false,sign] at q
  cases neg
  · have path := extendStep q (textstep%L.powerBase_28 _)
    refine ⟨_,_,?_,path.extend (by decide),.zero ?_⟩
    · keep_registers
    simp [get_put]
  · have path := extendStep (extendStep q (textstep%L.zeroPowerNegative _)) (textstep%L.zeroPowerNegative_4 _)
    refine ⟨_,_,?_,path,.divide ?_ ?_⟩
    · keep_registers
    all_goals simp [get_put]

theorem empty (h : At n textpc%L.powerBase_8 s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (flag : Slot m.data (p+24) (signWord neg)) (enough : need+7 ≤ gas) :
    Run n p need gas textpc%L.powerBase_8 s m
      (if neg then Spec.divZero .single false else .ok (.zero .single)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 1
  obtain ⟨b,hb,k,eq⟩ := Calls.one h sp .X20 24 flag i
  have fr : Frame s (s.put .X20 (signWord neg)) [.X20] := Frame.refl.put (by decide)
  have path := emptyPath (s := s.put .X20 (signWord neg)) (neg := neg) (by simp [get_put])
  exact (Run.release hb (sp.keep k) hi path (need := need) (gas := i) (by omega)).before h fr (.upper k) eq

/-! Reload the base and distinguish a genuine zero before starting the repeated squaring loop. -/

structure FrameData (d : MachineData) (p : Nat) (x : Value) (inv : Bool) : Prop where
  mant : Slot d p (BitVec.ofNat 64 (magnitude x).m)
  expo : Slot d (p+8) (BitVec.ofInt 64 (magnitude x).e)
  sign : Slot d (p+16) (signWord x.negative)
  flag : Slot d (p+24) (signWord inv)

theorem FrameData.keep {inv : Bool} (h : FrameData d p x inv) (lo : 196608 ≤ p) (hi : p+32 ≤ 262144)
    (k : CPU.PreservesUpper d e) : FrameData e p x inv :=
  ⟨h.mant.keep (by omega) k,h.expo.keep (by omega) k,h.sign.keep (by omega) k,h.flag.keep hi k⟩

def compute (x y : Value) : Evaluation Value :=
  if (magnitude x).m == 0 then
    if y.negative then Spec.divZero .single false else .ok (.zero .single)
  else answer (factorOf (magnitude x)) (clipped (magnitude y)) (lowBits (magnitude y))
    (x.negative && natural (magnitude y) % 2 == 1) y.negative

theorem useBase (h : At n textpc%L.powerBase s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (saved : FrameData m.data p x y.negative) (ok : Storable .single (magnitude x))
    (valid : Storable .single (magnitude y)) (pos : (magnitude y).m ≠ 0)
    (sign : s.get .X23 = signWord x.negative) (parts : Parts s (magnitude y))
    (enough : need+24569 ≤ gas) : Run n p need gas textpc%L.powerBase s m (compute x y) := by
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨b,hb,k,eq⟩ := Calls.two h sp .X17 .X14 0 saved.mant saved.expo (i+1)
  let t := (s.put .X17 (.ofNat 64 (magnitude x).m)).put .X14 (.ofInt 64 (magnitude x).e)
  have f : Frame s t [.X17,.X14] := by unfold t;keep_registers
  have mant : (t.get .X17).toNat = (magnitude x).m := by
    have le : (magnitude x).m < 2^64 := by
      rcases ok with z | ⟨norm,_,_⟩
      · rw [z];decide
      exact norm.fits
    simp [t,get_put,Nat.mod_eq_of_lt le]
  have z : (t.get .X17 != 0) = true ↔ (magnitude x).m ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,mant];rfl
  obtain ⟨c,hc,k',eq'⟩ := hb.step (textstep%L.powerBase_4 t) i
  have kept := k.trans k'
  have flag := saved.flag.keep hi kept (by have := sp.lower;omega)
  simp only [z] at hc
  simp only [compute,beq_iff_eq]
  by_cases zero : (magnitude x).m = 0
  · rw [ite_eq_right (fun k => k zero)] at hc
    rw [ite_eq_left zero]
    exact (empty hc (sp.keep kept) hi flag (need := need) (gas := i) (by omega)).before
      h f (.upper kept) (eq.trans eq')
  rw [ite_eq_left zero] at hc
  rw [ite_eq_right zero]
  exact (initial hc (sp.keep kept) hi ok zero valid pos mant (by simp [t,get_put])
    ((f.reg _ (by decide)).trans sign)
    (by rw [f.reg _ (by decide),parts.count]) (by rw [f.reg _ (by decide),parts.bits])
    flag (need := need) (gas := i) (by omega)).before h f (.upper kept) (eq.trans eq')

/-! A negative base rejects a nonzero fraction and also a nonzero exponent whose magnitude is less than one. -/

def denied (x y : Value) :=
  x.negative && ((magnitude y).e < 129 || lowBits (magnitude y) != 0)

def branch (x y : Value) : Int64 :=
  if denied x y then textpc%L.powerIllegal else textpc%L.powerBase

theorem domain (ok : Storable .single (magnitude y)) (nz : (magnitude y).m ≠ 0)
    (parts : Parts s (magnitude y)) (sign : s.get .X23 = signWord x.negative) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.powerSignCheck_4 s (branch x y) t := by
  have p := Path.step (textstep%L.powerSignCheck_4 s)
  rw [sign] at p
  unfold branch denied
  cases sg : x.negative
  · rw [sg] at p
    exact ⟨_,.refl,p.extend (by decide)⟩
  rw [sg] at p
  have q := extendStep p (textstep%L.powerSignCheck_8 _)
  have cond : (s.get .X3 != 0) = true ↔ lowBits (magnitude y) ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,parts.bits];rfl
  simp only [cond] at q
  by_cases z : lowBits (magnitude y) = 0
  · rw [ite_eq_right (fun k => k z)] at q
    have r := extendStep (extendStep q (textstep%L.powerSignCheck_12 _)) (textstep%L.powerSignCheck_16 _)
    have pos := (bounds ok nz).2.2.1
    have ge : (129:Word) ≤ s.get .X14 ↔ 129 ≤ (magnitude y).e := by
      rw [BitVec.le_def,parts.exponent,show (129:Word).toNat = 129 from rfl];omega
    simp only [compared_ge,decide_eq_true_eq,ge] at r
    simp only [z,bne_self_eq_false,Bool.or_false,Bool.true_and,decide_eq_true_eq]
    by_cases small : (magnitude y).e < 129
    · rw [ite_eq_right (by omega : ¬129 ≤ (magnitude y).e)] at r
      rw [ite_eq_left small]
      exact ⟨_,.cmp .refl,r⟩
    rw [ite_eq_left (by omega : 129 ≤ (magnitude y).e)] at r
    rw [ite_eq_right small]
    exact ⟨_,.cmp .refl,r⟩
  rw [ite_eq_left z] at q
  simp only [bne_iff_ne.mpr z,Bool.or_true,Bool.true_and,ite_true]
  exact ⟨_,.refl,q.extend (by decide)⟩

theorem realSpec (zero : (magnitude x).m = 0 → x.negative = false) :
    real x y =
      if (magnitude y).m = 0 then .ok (Value.fromInteger .single 1)
      else if denied x y then .error .illegal else compute x y := by
  let good := answer (factorOf (magnitude x)) (clipped (magnitude y)) (lowBits (magnitude y))
    (x.negative && natural (magnitude y) % 2 == 1) y.negative
  let z : Evaluation Value := if y.negative then Spec.divZero .single false else .ok (.zero .single)
  change (if (magnitude y).m == 0 then .ok (Value.fromInteger .single 1)
    else if (magnitude x).m == 0 then z else if denied x y then .error .illegal else good) =
    (if (magnitude y).m = 0 then .ok (Value.fromInteger .single 1)
    else if denied x y then .error .illegal else if (magnitude x).m == 0 then z else good)
  simp only [beq_iff_eq]
  by_cases a : (magnitude x).m = 0
  · have off : denied x y = false := by rw [denied,zero a];rfl
    simp only [off,Bool.false_eq_true,ite_false]
  simp only [ite_eq_right a]

/-! From the second converted operand, follow every real exponent through the physical stack and all arithmetic loops. -/

theorem decideBase (h : At n textpc%L.powerSignCheck s m) (sp : Space m.data p)
    (hi : p+32 ≤ 262144) (saved : FrameData m.data p x y.negative)
    (ok : Storable .single (magnitude x)) (valid : Storable .single (magnitude y))
    (nz : (magnitude y).m ≠ 0) (parts : Parts s (magnitude y))
    (enough : need+24574 ≤ gas) : Run n p need gas textpc%L.powerSignCheck s m
      (if denied x y then .error .illegal else compute x y) := by
  obtain ⟨i,rfl⟩ := splitGas gas 5
  obtain ⟨b,hb,k,eq⟩ := Calls.one h sp .X23 16 saved.sign (i+4)
  have f : Frame s (s.put .X23 (signWord x.negative)) [.X23] := Frame.refl.put (by decide)
  obtain ⟨t,fr,path⟩ := domain (x := x) (y := y) valid nz (parts.frame f) (by simp [get_put])
  obtain ⟨g,u,le,hu,k',eq'⟩ := hb.walk path i
  have kept := k.trans k'
  have ft := f.trans (fr.weaken (by simp))
  unfold branch at hu
  split
  · rename_i bad
    rw [ite_eq_left bad] at hu
    exact (invalid hu (sp.keep kept) hi (need := need) (gas := g) (by omega)).before
      h ft (.upper kept) (eq.trans eq')
  · rename_i good
    rw [ite_eq_right good] at hu
    exact (useBase hu (sp.keep kept) hi (saved.keep sp.lower hi kept) ok valid nz
      (by rw [fr.reg _ (by decide)];simp [get_put]) (parts.frame ft)
      (need := need) (gas := g) (by omega)).before h ft (.upper kept) (eq.trans eq')

theorem singleZero (single : x.kind = .single) (zero : (magnitude x).m = 0) : x.negative = false := by
  cases x with
  | integer | double => contradiction
  | single f => exact Entry.Conversion.sign_zero (p := .single) (bits := f.bits.toNat) zero

theorem singleValid (single : x.kind = .single) : Storable .single (magnitude x) := by
  cases x with
  | integer | double => contradiction
  | single f => exact Entry.Packed.storable_unpack _ _ f.bits.toNat_lt

theorem realRun (h : At n textpc%L.powerSplit s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (saved : FrameData m.data p x y.negative) (first : x.kind = .single)
    (second : y.kind = .single) (val : Holds s y) (enough : need+24588 ≤ gas) :
    Run n p need gas textpc%L.powerSplit s m (real x y) := by
  obtain ⟨num,ok⟩ := Entry.Scan.Extended.Arithmetic.number (p := .single) val second
  rw [realSpec (singleZero first)]
  split
  · rename_i empty
    have q := Path.step (textstep%L.powerSplit s)
    have z : (s.get .X17 == 0) = true := by
      rw [beq_iff_eq,←BitVec.toNat_inj,num.mantissa,empty];rfl
    rw [ite_eq_left z] at q
    obtain ⟨i,rfl⟩ := splitGas gas 1
    obtain ⟨g,u,le,hu,k,eq⟩ := h.walk q i
    exact (unit hu (sp.keep k) hi num.code (need := need) (gas := g) (by omega)).before
      h (Frame.refl (rs := regs)) (.upper k) eq
  · rename_i nz
    obtain ⟨t,fr,parts,path⟩ := splitExponent ok nz num
    obtain ⟨i,rfl⟩ := splitGas gas 14
    obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path i
    exact (decideBase hu (sp.keep k) hi (saved.keep sp.lower hi k) (singleValid first) ok nz
      parts (need := need) (gas := g) (by omega)).before h fr (.upper k) eq

end GWBasic.Proofs.Text.Expression.Binary.Power
