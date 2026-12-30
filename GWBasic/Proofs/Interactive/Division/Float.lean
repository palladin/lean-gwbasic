import GWBasic.Proofs.Interactive.Division.Normalize
import GWBasic.Proofs.Interactive.Division.Zero
import GWBasic.Proofs.Interactive.Comparison.Run

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic.Divide

open GWBasic.Core GWBasic.AArch64
open Spec (Value)
open Spec.MBF
open_packed

variable {s : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x y : Magnitude} {l r : Value}

verify_pc L.sumPromote_72 .. L.sumPromote_116

theorem quotient {e : Int} (code : s.get .X15 = widthCode p)
    (sign : s.get .X23 = signWord neg) (exp : s.get .X14 = BitVec.ofInt 64 e)
    (rem : (s.get .X16).toNat = x.m) (div : (s.get .X17).toNat = y.m)
    (nx : Normal p x.m) (ny : Normal p y.m) (pos : 0 < e) (hi : e ≤ 383)
    (lo : n+599 ≤ gas) :
    let m := divideDigits (p.width+8) x.m y.m 0
    Done s (exec gas pc%L.divideStart s) n
      (Spec.MBF.finish p neg (if m < 2^(p.width+7) then ⟨2*m,e-1⟩ else ⟨m,e⟩)) := by
  obtain ⟨g,t,left,run,fr,mant,cap⟩ := bits rem div code ny (by omega : n+78+521 ≤ gas)
  dsimp only
  rw [run]
  exact (normalize ((fr.reg _ (by decide)).trans code) ((fr.reg _ (by decide)).trans sign)
    ((fr.reg _ (by decide)).trans exp) mant cap (Proofs.Division.quotient_range p nx.1 ny.2)
    pos hi left).before fr

private theorem signed {u v : Bool} (lhs : s.get .X3 = signWord u)
    (ex : s.get .X7 = BitVec.ofInt 64 (x.e+129)) (man : (s.get .X16).toNat = x.m) (right : Number p y s)
    (sign : s.get .X23 = signWord v) (nx : Normal p x.m) (ny : Normal p y.m)
    (pos : 0 < x.e-y.e+129) (hi : x.e-y.e+129 ≤ 383)
    (lo : n+604 ≤ gas) :
    Done s (exec gas pc%L.sumPromote_100 s) n (Spec.MBF.finish p (u != v) (divide p x y)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 5
  unfold divide
  simp only [beq_eq_false_iff_ne.mpr nx.nonzero, decide_eq_false (by omega : ¬ x.e-y.e+129 ≤ 0),
    Bool.or_self, Bool.false_eq_true, ite_false]
  scan_pc L.sumPromote_100 .. L.sumPromote_112
  simp only [BitVec.shiftLeft_zero]
  let a := s.put .X14 (s.get .X7 - s.get .X14)
  let b := (compared a .X3 (a.get .X23)).put .X23 0
  have fb : Frame s b [.X14,.X23] := by unfold b a; keep_registers
  have exp : b.get .X14 = BitVec.ofInt 64 (x.e-y.e+129) := by
    simp only [b,a,get_put,get_compared,reduceCtorEq,ite_false,ite_true,ex,right.exponent]
    rw [show x.e-y.e+129 = x.e+129-y.e by omega,Int.sub_eq_add_neg,BitVec.ofInt_add (x.e+129) (-y.e),
      BitVec.sub_eq_add_neg,BitVec.ofInt_neg]
  have test : b.equal = true ↔ u = v := by
    change (compared a .X3 (a.get .X23)).equal = true ↔ _
    simp only [compared_eq,beq_iff_eq,a,get_put,reduceCtorEq,ite_false,lhs,sign]
    cases u <;> cases v <;> decide
  have preserve {t : CPU.State} (f : Frame s t [.X14,.X23]) (e : t.get .X14 = BitVec.ofInt 64 (x.e-y.e+129))
      (sg : t.get .X23 = signWord (u != v)) {k : Nat} (enough : n+599 ≤ k) :=
    quotient (s := t) (x := x) (y := y) ((f.reg _ (by decide)).trans right.code) sg e
      ((congrArg BitVec.toNat (f.reg .X16 (by decide))).trans man)
      ((congrArg BitVec.toNat (f.reg .X17 (by decide))).trans right.mantissa) nx ny pos hi enough
  by_cases eq : u = v
  · rw [ite_eq_left (test.mpr eq)]
    exact (preserve fb exp (by simp [b,get_put,eq,signWord]) (by omega : n+599 ≤ j+1)).before fb
  rw [ite_eq_right (mt test.mp eq)]
  scan_pc L.sumPromote_116 .. L.sumPromote_116
  have ft : Frame s (b.put .X23 1) [.X14,.X23] := fb.put (by decide)
  exact (preserve ft (by simp [get_put,exp]) (by simp [get_put,eq,signWord])
    (by omega : n+599 ≤ j)).before ft

private theorem nonzero {u v : Bool} (left : Second s x u) (right : Number p y s)
    (sign : s.get .X23 = signWord v) (a : Storable p x) (b : Storable p y) (nz : y.m ≠ 0)
    (lo : n+609 ≤ gas) :
    Done s (exec gas pc%L.sumPromote_80 s) n (Spec.MBF.finish p (u != v) (divide p x y)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  scan_pc L.sumPromote_80 .. L.sumPromote_84
  let c := compared s .X16 0
  have cmp : Frame s c [] := Frame.refl.cmp
  by_cases z : x.m = 0
  · rw [ite_eq_left (by simp [compared_eq]; rw [← BitVec.toNat_inj,left.man,z]; rfl)]
    simp only [divide,z,beq_self_eq_true,Bool.true_or,ite_true]
    exact (zero (s := c) right.code _ (by omega)).before cmp
  rw [ite_eq_right (by simp [compared_eq]; rw [← BitVec.toNat_inj,left.man]; exact z)]
  rcases a with rfl | ⟨nx,lx,hx⟩
  · exact False.elim (z rfl)
  rcases b with rfl | ⟨ny,ly,hy⟩
  · exact False.elim (nz rfl)
  obtain ⟨k,rfl⟩ := splitGas j 3
  scan_pc L.sumPromote_88 .. L.sumPromote_96
  simp only [BitVec.shiftLeft_zero]
  let d := c.put .X7 (c.get .X7 + 129)
  let t := compared d .X14 (d.get .X7)
  have ft : Frame s t [.X7] := by unfold t d c; keep_registers
  have exp : d.get .X7 = BitVec.ofInt 64 (x.e+129) := by
    simp only [d,c,get_put,ite_true,get_compared,left.expo,BitVec.ofInt_add]; rfl
  have test : (compared d .X14 (d.get .X7)).ge = true ↔ x.e-y.e+129 ≤ 0 := by
    rw [compared_ge,decide_eq_true_eq,BitVec.le_def,exp,
      show d.get .X14 = BitVec.ofInt 64 y.e by simp [d,c,get_put,get_compared,right.exponent],
      expNat (e := y.e) (by omega) (by omega),
      BitVec.ofInt_add,BitVec.toNat_add,expNat (by omega) (by omega)]
    change (x.e.toNat+129)%2^64 ≤ y.e.toNat ↔ _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases small : x.e-y.e+129 ≤ 0
  · rw [ite_eq_left (test.mpr small)]
    simp only [divide,decide_eq_true small,Bool.or_true,ite_true]
    exact (zero (s := t) ((ft.reg _ (by decide)).trans right.code) _ (by omega)).before ft
  rw [ite_eq_right (mt test.mp small)]
  exact (signed (s := t) ((ft.reg _ (by decide)).trans left.sign) exp
    ((congrArg BitVec.toNat (ft.reg .X16 (by decide))).trans left.man) (right.frame ft) ((ft.reg _ (by decide)).trans sign) nx ny
    (by omega) (by omega) (by omega : n+604 ≤ k)).before ft

theorem run (left : Holds s l) (right : Other s r)
    (oper : s.get .X8 = Flow.Expression.opWord .divide) (lo : n+1338 ≤ gas) :
    Outcome s (exec gas pc%L.sumFloat s) n (Spec.applyOp .divide l r) := by
  obtain ⟨j,rfl⟩ := splitGas gas 724
  obtain ⟨g,t,leftGas,run,fr,tag,lhs,rhs,sg,a,b⟩ := operands left right (op := 47) oper j
  let p := precision l.kind r.kind
  have fit₁ : Fits p l := by intro h; simp [p,precision,h]
  have fit₂ : Fits p r := by intro h; simp [p,precision,h]
  rw [promoteSign fit₁] at lhs
  rw [promoteSign fit₂] at sg
  obtain ⟨k,rfl⟩ := splitGas g 5
  rw [run]
  scan_pc L.sumPromote_60 .. L.sumPromote_64
  rw [ite_eq_right (by rw [compared_ge,tag]; decide)]
  rw [more (step%L.sumPromote_68 _),ite_eq_right (by rw [compared_eq,tag]; decide)]
  scan_pc L.sumPromote_72 .. L.sumPromote_76
  let u := compared (compared t .X5 47) .X17 0
  have fu : Frame t u [] := Frame.refl.cmp.cmp
  have saved : Second u (magnitude (promote p l)) l.negative := ⟨lhs.sign,lhs.expo,lhs.man⟩
  have test : u.equal = true ↔ (magnitude (promote p r)).m = 0 := by
    simp only [u,compared_eq,beq_iff_eq,get_compared,eqZero,rhs.mantissa,p]
  rw [Spec.applyOp]
  dsimp only
  by_cases z : (magnitude (promote p r)).m = 0
  · rw [ite_eq_left (test.mpr z),ite_eq_left (beq_iff_eq.mpr z)]
    exact (byZero (s := u) rhs.code lhs.sign (by omega : n+65 ≤ k)).before fr.cmp.cmp
  rw [ite_eq_right (mt test.mp z),ite_eq_right (mt beq_iff_eq.mp z)]
  exact (nonzero saved (rhs.frame fu) sg a b z (by omega : n+609 ≤ k)).outcome.before fr.cmp.cmp

end Arithmetic.Divide
end_images

end GWBasic.Proofs.Interactive.Entry
