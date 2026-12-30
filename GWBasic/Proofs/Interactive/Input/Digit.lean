import GWBasic.Proofs.Interactive.Input.Reading
import GWBasic.Proofs.Interactive.Input.Region

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Packed
open Expression.Radix (Base Acc)

variable {m : CPU.State} {n : Nat} {r : Base} {b : UInt8} {d : Nat}

def raw (b : UInt8) : Option Word :=
  let v := CPU.widen b
  if ¬(10 ≤ v-48) then some (v-48)
  else if 6 ≤ v-65 then none else some (v-65+10)

def checked (r : Base) (b : UInt8) : Option Word :=
  (raw b).bind fun w => if BitVec.ofNat 64 r.radix ≤ w then none else some w

set_option maxHeartbeats 1300000 in
private theorem decode_eq (r : Base) :
    ∀ b : UInt8, checked r b = (Expression.Radix.decode r b).map (BitVec.ofNat 64) := by
  cases r <;> decide +kernel

namespace Extended.Digit

def region : Text.Block.Region where
  cut pc := pc == textpc%L.redoInput || pc == textpc%L.fieldAccumulate_8

noncomputable abbrev exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Extended.Digit

both_images_in Extended.Digit

verify_pc L.fieldDigit .. L.fieldAccumulate_4

private theorem prepare (val : m.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) pc%L.fieldDigit_20 m =
      exec g (if (raw b).isSome then pc%L.fieldAccumulate else pc%L.redoInput) t ∧
      Frame m t [.X20] ∧ ∀ w, raw b = some w → t.get .X20 = w := by
  input_pc L.fieldDigit_20 .. L.fieldDigit_28
  simp only [compared_ge,get_put,ite_true,val,Bool.not_eq_true',decide_eq_false_iff_not,raw]
  by_cases dec : 10 ≤ CPU.widen b-48
  · simp only [ite_eq_right (not_not_intro dec)]
    input_pc L.fieldDigit_32 .. L.fieldDigit_40
    simp only [compared_ge,get_put,get_compared,ite_true,ite_false,reduceCtorEq,val,decide_eq_true_eq]
    by_cases letter : 6 ≤ CPU.widen b-65
    · simp only [ite_eq_left letter,Option.isSome_none,Bool.false_eq_true,ite_false]
      refine ⟨_,_,by omega,rfl,?_,fun _ h => nomatch h⟩
      keep_registers
    simp only [ite_eq_right letter]
    rw [more (step%L.fieldDigit_44 _)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    intro w h
    cases h
    simp [get_put,get_compared]
  simp only [ite_eq_left dec]
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  intro w h
  cases h
  simp [get_put,get_compared]

theorem decodeDigit (val : m.get .X1 = CPU.widen b) (width : m.get .X8 = .ofNat 64 r.radix)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.fieldDigit_20 m =
      exec g (if (Expression.Radix.decode r b).isSome then pc%L.fieldAccumulate_8 else pc%L.redoInput) t ∧
      Frame m t [.X20] ∧ ∀ d, Expression.Radix.decode r b = some d → t.get .X20 = .ofNat 64 d := by
  obtain ⟨g,t,left,run,fr,word⟩ := prepare val (gas+2)
  have spec := decode_eq r b
  unfold checked at spec
  cases eq : raw b with
  | none =>
    simp only [eq] at spec run
    have no : Expression.Radix.decode r b = none := by cases h : Expression.Radix.decode r b <;> rw [h] at spec <;> first | rfl | cases spec
    rw [no]
    exact ⟨g,t,by omega,run,fr,fun _ h => nomatch h⟩
  | some w =>
    have v := word w eq
    simp only [eq] at spec run
    obtain ⟨j,rfl⟩ := splitGas g 2
    rw [run]
    simp only [Option.isSome_some,ite_true]
    input_pc L.fieldAccumulate .. L.fieldAccumulate_4
    simp only [compared_ge,decide_eq_true_eq,BitVec.shiftLeft_zero,v,fr.reg _ (by decide : XReg.X8 ∉ [XReg.X20]),width]
    simp only [Option.bind_some] at spec
    cases dec : Expression.Radix.decode r b with
    | none =>
      rw [dec] at spec
      split at spec
      · rename_i h; rw [ite_eq_left h]; exact ⟨_,_,by omega,rfl,fr.cmp,fun _ e => nomatch e⟩
      contradiction
    | some d =>
      rw [dec] at spec
      split at spec
      · contradiction
      rename_i h
      rw [ite_eq_right h]
      refine ⟨_,_,by omega,rfl,fr.cmp,?_⟩
      intro k hk; cases hk
      rw [get_compared,v]; exact Option.some.inj spec

end_images

namespace Extended.Sum

def region : Text.Block.Region where
  cut pc := pc == textpc%L.redoInput || pc == textpc%L.fieldDigit

noncomputable abbrev exec := Text.Block.exec region

theorem more {gas pc dst s t}
    (h : Text.Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == Text.ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Text.Block.more h inside (fun _ impossible => False.elim impossible)

end Extended.Sum

both_images_in Extended.Sum

verify_pc L.fieldAccumulate_8 .. L.fieldAccumulate_24

theorem accumulate (a : Acc r n m) (base : r ≠ .decimal) (fit : n < 65536)
    (val : m.get .X20 = .ofNat 64 d) (digit : d < r.radix) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.fieldAccumulate_8 m =
      exec g (if n*r.radix+d < 65536 then pc%L.fieldDigit else pc%L.redoInput) t ∧
      Frame m t [.X0,.X17] ∧ Acc r (n*r.radix+d) t := by
  let k := n*r.radix+d
  have bound : k < 2^64 := by
    unfold k
    cases r <;> simp [Base.radix] at digit ⊢ <;> omega
  have ge : (BitVec.ofNat 64 k ≤ (65535 : Word)) ↔ k < 65536 := by
    rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact Nat.le_iff_lt_add_one
  let t := compared ((m.put .X17 (.ofNat 64 k)).put .X0 65535) .X0 (.ofNat 64 k)
  have f : Frame m t [.X0,.X17] := by unfold t; keep_registers
  have acc : Acc r k t := by
    refine ⟨Expression.Radix.Base.ready_keep a.ready f,
      (f.reg _ (by decide)).trans a.kind,(f.reg _ (by decide)).trans a.sign,?_⟩
    simp [t,get_put,get_compared]
  input_pc L.fieldAccumulate_8 .. L.fieldAccumulate_20
  have eq : m.get .X17*m.get .X8 + m.get .X20 = .ofNat 64 k := by
    rw [a.value,a.ready base,val,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  simp only [eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]
  change ∃ g u, _ ∧ exec (gas+1) (if !t.ge then pc%L.redoInput else pc%L.fieldAccumulate_24) t = _ ∧ _
  have check : t.ge = true ↔ k < 65536 := by
    simp only [t,compared_ge,get_put,ite_true,decide_eq_true_eq,ge]
  by_cases ok : k < 65536
  · rw [check.mpr ok,ite_eq_right (by decide),ite_eq_left ok,more (step%L.fieldAccumulate_24 _)]
    exact ⟨_,_,by omega,rfl,f,acc⟩
  rw [ite_eq_left (by simp [Bool.eq_false_iff,check,ok]),ite_eq_right ok]
  exact ⟨_,_,by omega,rfl,f,acc⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Flow.Input
