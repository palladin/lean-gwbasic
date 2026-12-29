import GWBasic.Proofs.Interactive.Loop.Store

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Value NumericType)
open Packed Arithmetic
open Spec.MBF

variable {m : CPU.State} {gas budget : Nat} {v : Value} {j : Fin 26} {kind : NumericType}
  {w : Value}

private theorem singlePlus (a b : Value) (x : a.kind = .single) (y : b.kind = .single) :
    (Value.binary .plus a b).1.kind = .single := by
  have finishKind (neg : Bool) (z : Magnitude) : (finish .single neg z).1.kind = .single := by
    rw [finish]; dsimp only; split <;> rfl
  cases a <;> cases b <;> try contradiction
  change (Add.ordered .single _ _ _ _).1.kind = .single
  rw [Add.ordered]
  split <;> apply finishKind

/-- Addition in the counter's own precision can already have issued an
overflow warning. The following conversion can only fail in the integer bank. -/
theorem ordinary (x : v.kind = kind) (y : w.kind = kind) (ne : kind ≠ .double) :
    let sum := (Value.binary .plus v w).1
    sum.coerceTo kind = .error .overflow ∨ ∃ z, sum.coerceTo kind = .ok z := by
  cases kind with
  | double => contradiction
  | integer =>
    dsimp only
    rw [Value.coerceTo]
    split
    · exact .inr ⟨_,rfl⟩
    exact .inl rfl
  | single =>
    have typed := singlePlus _ _ x y
    generalize (Value.binary .plus v w).1 = z at typed ⊢
    cases z <;> try contradiction
    exact .inr ⟨_,rfl⟩

verify_pc L.incremented_12 .. L.incremented_36

theorem calls : Conversion.Calls pc%L.incremented_16 pc%L.incremented_20 pc%L.incremented_24 :=
  ⟨fun _ _ => more (step%L.incremented_16 _),fun _ _ => more (step%L.incremented_20 _)⟩

abbrev convRegs : List XReg := .X8 :: Conversion.callRegs

theorem convert (mode : m.get .X6 = 63999) (dest : m.get .X2 = .ofNat 64 (slot j kind))
    (val : Holds m v) (lo : budget+383 ≤ gas) :
    ∃ g t, budget ≤ g ∧ exec gas pc%L.atomReady m = exec g
      (Conversion.exitPC (v.coerceTo kind) pc%L.incremented_24) t ∧
      Frame m t convRegs ∧ Conversion.Result t (v.coerceTo kind) := by
  obtain ⟨l,rfl⟩ := splitGas gas 7
  obtain ⟨a,step,fa⟩ := special (.inr (.inr mode)) l
  obtain ⟨k,rfl⟩ := splitGas l 4
  let b := compared (a.put .X0 63999) .X6 ((a.put .X0 63999).get .X0)
  have fb : Frame m b [.X0] := (fa.put (by decide)).cmp
  obtain ⟨i,rfl⟩ := splitGas k 8
  obtain ⟨g,u,left,first,fu,code⟩ := Assignment.counterWidth ((fb.reg _ (by decide)).trans dest)
    pc%L.incremented_16 i
  have before : Frame m u [.X0,.X30,.X8] := (fb.weaken (by decide)).trans (fu.weaken (by decide))
  obtain ⟨p,rfl⟩ := splitGas g 364
  obtain ⟨q,t,low,second,ft,answer⟩ := calls.run (val.frame before) code p
  refine ⟨q,t,by omega,?_,(before.weaken (by decide)).trans (ft.weaken (by decide)),answer⟩
  rw [step]
  execute_pc L.incremented .. L.incremented_8
  rw [ite_eq_right (by simp [compared_eq,get_put,fa.reg .X6 (by decide),mode,BitVec.shiftLeft_zero]),
    more (step%L.incremented_12 _)]
  rw [BitVec.shiftLeft_zero]
  exact first.trans second

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
