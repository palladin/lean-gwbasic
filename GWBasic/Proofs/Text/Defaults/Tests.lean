import GWBasic.Proofs.Text.Defaults.Read

/-! The two separators and the inclusive ordering check. -/

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Screen (Aligned Edge)
open Spec.Session (typeLetter typeRange)
open Interactive.Entry.Flow (split_cons head_cons)

variable {i j need n : Nat} {b : UInt8} {c : Char}

open Control.Path
open Interactive.Entry (compared compared_ge compared_eq leading)

theorem dash (h : At w env shadow r loc lines last xs textpc%L.defineDouble_20 s m)
    (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if head xs = 45 then textpc%L.defineDouble_32 else textpc%L.defRange) t u ∧
      t.get .X3 = s.get .X3 ∧ t.get .X5 = s.get .X3 ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X5 (s.get .X3)
  let t := compared a .X1 45
  have fr : Frame s t [.X5] := (Frame.refl.put (by decide)).cmp
  have cmp : t.equal = true ↔ head xs = 45 := by
    have test : ∀ b : UInt8, CPU.widen b = 45 ↔ b = 45 := by decide +kernel
    unfold t
    rw [compared_eq,beq_iff_eq,show a.get .X1 = s.get .X1 from fr.reg _ (by decide),h.cur.head]
    exact test _
  have path : exec 3 textpc%L.defineDouble_20 s =
      exec 0 (if head xs = 45 then textpc%L.defineDouble_32 else textpc%L.defRange) t := by
    rw [more (textstep%L.defineDouble_20 s),more (textstep%L.defineDouble_24 a),
      more (textstep%L.defineDouble_28 t)]
    by_cases test : head xs = 45
    · simp [cmp.mpr test,test]
    · simp [Bool.eq_false_iff.mpr (mt cmp.mp test),test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  have val : a.get .X5 = s.get .X3 := by simp [a,get_put]
  exact ⟨t,b,⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩,fr.reg _ (by decide),val,same⟩

theorem order (h : At w env shadow r loc lines last xs textpc%L.defineDouble_48 s m)
    (lo : s.get .X3 = .ofNat 64 i) (hi : s.get .X5 = .ofNat 64 j)
    (small : i < 26) (small' : j < 26) (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if i ≤ j then textpc%L.defineDouble_56 else textpc%L.syntax) t u ∧
      t.get .X3 = s.get .X3 ∧ t.get .X5 = s.get .X5 ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X5 (s.get .X3)
  have fr : Frame s t [] := Frame.refl.cmp
  have cmp : t.ge = true ↔ i ≤ j := by
    unfold t
    rw [compared_ge,decide_eq_true_eq,hi,lo,BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  have path : exec 2 textpc%L.defineDouble_48 s =
      exec 0 (if i ≤ j then textpc%L.defineDouble_56 else textpc%L.syntax) t := by
    rw [more (textstep%L.defineDouble_48 s),BitVec.shiftLeft_zero,more (textstep%L.defineDouble_52 t)]
    by_cases test : i ≤ j
    · simp [cmp.mpr test,test]
    · simp [Bool.eq_false_iff.mpr (mt cmp.mp test),test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  exact ⟨t,b,⟨now,h.src.keep fr,h.cur.keep fr⟩,rfl,rfl,same⟩

theorem comma (h : At w env shadow r loc lines last xs textpc%L.defLetter_16 s m)
    (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if head xs = 44 then textpc%L.defineDouble else textpc%L.defLetter_24) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X1 44
  have fr : Frame s t [] := Frame.refl.cmp
  have cmp : t.equal = true ↔ head xs = 44 := by
    have test : ∀ b : UInt8, CPU.widen b = 44 ↔ b = 44 := by decide +kernel
    unfold t
    rw [compared_eq,beq_iff_eq,h.cur.head]
    exact test _
  have path : exec 2 textpc%L.defLetter_16 s =
      exec 0 (if head xs = 44 then textpc%L.defineDouble else textpc%L.defLetter_24) t := by
    rw [more (textstep%L.defLetter_16 s),more (textstep%L.defLetter_20 t)]
    by_cases test : head xs = 44
    · rw [ite_eq_left (cmp.mpr test),ite_eq_left test]
    · rw [ite_eq_right (mt cmp.mp test),ite_eq_right test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  exact ⟨t,b,⟨now,h.src.keep fr,h.cur.keep fr⟩,same⟩


end GWBasic.Proofs.Text.Defaults
