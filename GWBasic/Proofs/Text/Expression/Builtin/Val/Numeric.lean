import GWBasic.Proofs.Text.Expression.Builtin.Val.Decimal

/-! The numeric branch recognizes a leading point or digit and returns integer zero on any other input. -/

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


verify_text L.valueDigit .. L.valueZero_16

theorem zero {line : Word} (h : At n textpc%L.valueZero s m) (neg : Bool) (fuel : need+5 ≤ gas) :
    ParsedAt n need gas s m neg line (pure (.integer 0)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 5
  have path := steps% L.valueZero .. L.valueZero_16 from s
  obtain ⟨g,u,le,last,upper,eq⟩ := h.walk path k
  let t := (((s.put .X15 2).put .X17 0).put .X23 0).put .X14 0
  have fr : Frame s t [.X15,.X17,.X23,.X14] := by unfold t;keep_registers
  have val : Holds t (.integer 0) := by
    refine ⟨?_,?_,?_⟩
    all_goals simp [t,get_put];try rfl
  have result : reply neg false (.integer 0) = pure (.integer 0) := by cases neg <;> rfl
  rw [←result]
  exact .ok (g:=g) (u:=u) (by omega) (.frame fr) last upper val (by intro;decide) (by
    rw [show message false = [] from rfl,output,List.foldr_nil]
    unfold cycle;exact eq)

def destination (b : UInt8) : Int64 := if begins b then textpc%L.decimalStart else textpc%L.valueZero

theorem route (s : CPU.State) (byte : s.get .X1 = CPU.widen b) :
    ∃ t, Path 6 textpc%L.valueDigit_16 s (destination b) t ∧
      Frame s t [.X12,.X0] ∧ t.get .X12 = 0 := by
  have path := steps% L.valueDigit_16 .. L.valueDigit_24 from s
  have dot : CPU.widen b = 46 ↔ b = 46 := (by decide +kernel : ∀ b : UInt8, CPU.widen b = 46 ↔ b = 46) b
  by_cases eq : b = 46
  · rw [ite_eq_left (by rw [compared_eq,get_put,ite_eq_right (by decide),beq_iff_eq,byte];exact dot.mpr eq)] at path
    rw [destination,ite_eq_left (show begins b from Or.inl eq)]
    exact ⟨_,path.extend (by decide),(Frame.refl.put (by decide)).cmp,by simp [get_compared,get_put]⟩
  rw [ite_eq_right (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,byte,beq_iff_eq,dot,eq,not_false_eq_true])] at path
  have rest := extendStep (extendStep (extendStep path (textstep%L.valueDigit_28 _))
    (textstep%L.valueDigit_32 _)) (textstep%L.valueDigit_36 _)
  have dig : ¬10 ≤ CPU.widen b - 48 ↔ digit b :=
    (by decide +kernel : ∀ b : UInt8, ¬10 ≤ CPU.widen b - 48 ↔ digit b) b
  simp only [compared_ge,get_put,ite_true,get_compared,reduceCtorEq,ite_false,byte,Bool.not_eq_true',
    decide_eq_false_iff_not,dig] at rest
  simp only [destination,begins,eq,false_or]
  exact ⟨_,rest,((Frame.refl.put (by decide)).cmp.put (by decide)).cmp,
    by simp [get_compared,get_put]⟩

theorem numeric (h : At n textpc%L.valueDigit_16 s m)
    (buf : InputAt s j bs) (mark : s.get .X7 = 65533) (dest : s.get .X3 = 63600)
    (fuel : need+786438 ≤ gas) : Parsed n need gas s m neg (decimal neg bs) := by
  obtain ⟨k,rfl⟩ := splitGas gas 6
  obtain ⟨t,path,fr,flag⟩ := route s buf.head
  obtain ⟨g,u,le,last,upper,eq⟩ := h.walk path k
  refine ParsedAt.prefixRun ?_ (.frame fr) upper eq
  by_cases yes : begins (bs.headD 0)
  · rw [destination,ite_eq_left yes] at last
    cases bs with
    | nil => exact False.elim ((by decide : ¬begins 0) yes)
    | cons b tail =>
      exact number last (buf.keep fr) yes ((fr.reg _ (by decide)).trans mark)
        ((fr.reg _ (by decide)).trans dest) flag (by omega)
  rw [destination,ite_eq_right yes] at last
  have fail : decimal neg bs = pure (.integer 0) := by
    cases bs with
    | nil => rfl
    | cons b tail =>
      have bad : ((Char.ofNat b.toNat).isDigit || Char.ofNat b.toNat == '.') = false :=
        Bool.eq_false_iff.mpr (mt (starts b).mp yes)
      unfold decimal
      simp only [chars,List.map_cons,List.head?_cons,bad]
      rfl
  rw [fail]
  exact zero last neg (by omega)

end GWBasic.Proofs.Text.Expression.Builtin.Val
