import GWBasic.Proofs.Text.Expression.Builtin.Val.Memory

/-! The skip branches in copyValue discard exactly spaces, tabs and line feeds. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}


verify_text L.parseValue_16 .. L.copyValue_8
verify_text L.copyValue_16 .. L.copyValue_32
verify_text L.copyValue_40 .. L.copyValue_44

abbrev changes : List XReg := [.X0,.X3,.X19]

def copyPC (b : UInt8) : Int64 := if takeByte b then textpc%L.copyValue_36 else textpc%L.copyValue

theorem classify (val : s.get .X0 = CPU.widen b) :
    ∃ t, Frame s t [.X19] ∧ Path 5 textpc%L.copyValue_16 s (copyPC b) t := by
  have path := steps% L.copyValue_16 .. L.copyValue_20 from s
  have space : CPU.widen b = 32 ↔ b = 32 := (by decide +kernel : ∀ b : UInt8, CPU.widen b = 32 ↔ b = 32) b
  by_cases blank : b = 32
  · rw [ite_eq_left (by rw [compared_eq,beq_iff_eq,val];exact space.mpr blank)] at path
    rw [copyPC,ite_eq_right (by rw [takeByte_iff];simp [blank])]
    exact ⟨_,Frame.refl.cmp,path.extend (by decide)⟩
  rw [ite_eq_right (by simp only [compared_eq,beq_iff_eq,val,space,blank,not_false_eq_true])] at path
  have rest := extendStep (extendStep (extendStep path (textstep%L.copyValue_24 _))
    (textstep%L.copyValue_28 _)) (textstep%L.copyValue_32 _)
  have valid : 2 ≤ CPU.widen b - 9 ↔ b ≠ 9 ∧ b ≠ 10 :=
    (by decide +kernel : ∀ b : UInt8, 2 ≤ CPU.widen b - 9 ↔ b ≠ 9 ∧ b ≠ 10) b
  have eq : takeByte b = true ↔ b ≠ 9 ∧ b ≠ 10 := by simp [takeByte_iff,blank]
  simp only [compared_ge,get_put,ite_true,get_compared,val,Bool.not_eq_true',decide_eq_false_iff_not,
    valid,ite_not] at rest
  unfold copyPC
  simp only [eq]
  exact ⟨_,(Frame.refl.cmp.put (by decide)).cmp,rest⟩

theorem read (h : At n textpc%L.copyValue s m) (span : Span s m.data i x j out)
    (lt : j < (Variables.chars x).length) (gas : Nat) :
    let b := (Variables.chars x)[j]
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n (copyPC b) t u ∧
      t.get .X3 = .ofNat 64 (j+1) ∧ t.get .X0 = CPU.widen b ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let b := (Variables.chars x)[j]
  have short := span.slot.short
  have ne : s.get .X3 ≠ s.get .X8 := by
    have size : j < x.length := by simpa [Variables.chars,String.length_toList] using lt
    rw [span.idx,span.len,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  let q := compared s .X3 (s.get .X8 <<< 0)
  let a := q.put .X3 (q.get .X3 + 1)
  have fa : Frame s a changes := Frame.refl.cmp.put (by decide)
  have inc : a.get .X3 = .ofNat 64 (j+1) := by
    simp [a,q,get_put,get_compared,span.idx];simp only [BitVec.ofNat_add]
  have loc : a.get .X17 + a.get .X3 = address i + .ofNat 64 (j+1) := by
    rw [fa.reg _ (by decide),span.src,inc]
  obtain ⟨m₁,h₁,k₁,e₁⟩ := h.step (textstep%L.copyValue s) (gas+8)
  obtain ⟨m₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.copyValue_4 q) (gas+7)
  rw [ite_eq_right (by simp [q,compared_eq,ne])] at h₂
  obtain ⟨m₃,h₃,k₃,e₃⟩ := h₂.step (textstep%L.copyValue_8 q) (gas+6)
  have act := Temps.loadIndexed (pc:=textpc%L.copyValue_12) (h₃.rep.state.data.pc a.pc)
    .X0 .X17 .X3 loc ((span.slot.keep (k₁.trans (k₂.trans k₃))).chars j lt)
  obtain ⟨m₄,h₄,k₄,e₄⟩ := h₃.assign act (gas+5)
  let r := a.put .X0 (CPU.widen b)
  have value : r.get .X0 = CPU.widen b := by rw [get_put,ite_eq_left rfl]
  obtain ⟨t,ft,path⟩ := classify value
  obtain ⟨g,u,le,last,k,eq⟩ := h₄.walk path gas
  refine ⟨g,t,u,le,(fa.put (by decide)).trans (ft.weaken (by decide)),last,?_,
    (ft.reg _ (by decide)).trans value,k₁.trans (k₂.trans (k₃.trans (k₄.trans k))),
    e₁.trans (e₂.trans (e₃.trans (e₄.trans eq)))⟩
  rw [ft.reg _ (by decide)];simp [r,get_put,inc]

end GWBasic.Proofs.Text.Expression.Builtin.Val
