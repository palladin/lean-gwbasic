import GWBasic.Proofs.Text.Defaults.Letter
import GWBasic.Proofs.Text.Control.NextChar

namespace GWBasic.Proofs.Text.Defaults

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_ge compared_eq leading)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment)
open Control (Tail)
open Spec (Code spaces)
open Control.Path

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {last : Nat} {i j : Nat} {b : UInt8} {c : Char}

/-! The two letter tests subtract 65 and use an unsigned comparison.
Budgeting per remaining byte pays for each skip of a run of spaces. -/

verify_text L.defineDouble .. L.defineDouble_56

def allowance (xs : Code) := 2000200+200*(packed xs).length

theorem At.take (h : At w env shadow r loc lines last (.char c :: xs) pc s m)
    (tail : Tail r xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec)))
    (budget : allowance (.char c :: xs) ≤ gas + 10)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, allowance (spaces xs) + 180 ≤ g ∧
      At w env shadow r loc lines last (spaces xs) dst t u ∧ Frame s t nextRegs ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit : allowance (spaces xs) + 180 + 7 + leading (packed xs)*5 ≤ gas := by
    have le := tail.toTokens.length
    change leading (packed xs) + (packed (spaces xs)).length = (packed xs).length at le
    unfold allowance at *
    change 2000200+200*((packed xs).length+1) ≤ _ at budget
    omega
  obtain ⟨g,t,u,le,active,fr,cur,same⟩ := callNext (bs := packed xs) (b := c.toNat.toUInt8)
    (dst := dst) h.live h.cur bl fit ordinary
  rw [tail.toTokens.bytes] at cur
  exact ⟨g,t,u,le,⟨active,h.src.keep fr,cur⟩,fr,same⟩

def index (b : UInt8) := CPU.widen b - 65

theorem inRange : ∀ b : UInt8, (index b < 26 ↔ alpha b) ∧
    (alpha b → index b = .ofNat 64 (b.toNat - 65)) := by decide +kernel

theorem first (h : At w env shadow r loc lines last xs textpc%L.defineDouble_4 s m)
    (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if alpha (head xs) then textpc%L.defineDouble_16 else textpc%L.syntax) t u ∧
      t.get .X3 = index (head xs) ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X3 (s.get .X1 - 65)
  let t := compared a .X3 26
  have fr : Frame s t [.X3] := (Frame.refl.put (by decide)).cmp
  have eq : a.get .X3 = index (head xs) := by
    unfold a
    rw [get_put,ite_eq_left rfl,h.cur.head];rfl
  have cmp : t.ge = true ↔ ¬alpha (head xs) := by
    unfold t
    rw [compared_ge,decide_eq_true_eq,eq,←(inRange _).1,BitVec.le_def,BitVec.lt_def];omega
  have path : exec 3 textpc%L.defineDouble_4 s =
      exec 0 (if alpha (head xs) then textpc%L.defineDouble_16 else textpc%L.syntax) t := by
    rw [more (textstep%L.defineDouble_4 s),more (textstep%L.defineDouble_8 a),
      more (textstep%L.defineDouble_12 t)]
    by_cases test : alpha (head xs)
    · rw [ite_eq_right (mt cmp.mp (fun no => no test)),ite_eq_left test]
    · rw [ite_eq_left (cmp.mpr test),ite_eq_right test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  exact ⟨t,b,⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩,eq,same⟩

theorem second (h : At w env shadow r loc lines last xs textpc%L.defineDouble_36 s m)
    (gas : Nat) :
    ∃ t u, At w env shadow r loc lines last xs
      (if alpha (head xs) then textpc%L.defineDouble_48 else textpc%L.syntax) t u ∧
      t.get .X5 = index (head xs) ∧ t.get .X3 = s.get .X3 ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X5 (s.get .X1 - 65)
  let t := compared a .X5 26
  have fr : Frame s t [.X5] := (Frame.refl.put (by decide)).cmp
  have eq : a.get .X5 = index (head xs) := by
    unfold a
    rw [get_put,ite_eq_left rfl,h.cur.head];rfl
  have cmp : t.ge = true ↔ ¬alpha (head xs) := by
    unfold t
    rw [compared_ge,decide_eq_true_eq,eq,←(inRange _).1,BitVec.le_def,BitVec.lt_def];omega
  have path : exec 3 textpc%L.defineDouble_36 s =
      exec 0 (if alpha (head xs) then textpc%L.defineDouble_48 else textpc%L.syntax) t := by
    rw [more (textstep%L.defineDouble_36 s),more (textstep%L.defineDouble_40 a),
      more (textstep%L.defineDouble_44 t)]
    by_cases test : alpha (head xs)
    · rw [ite_eq_right (mt cmp.mp (fun no => no test)),ite_eq_left test]
    · rw [ite_eq_left (cmp.mpr test),ite_eq_right test]
  obtain ⟨b,now,same⟩ := reach h.live fr path gas
  exact ⟨t,b,⟨now,h.src.keep fr,Control.Reference.keep h.cur fr⟩,eq,fr.reg _ (by decide),same⟩

/-! The two separators and the inclusive ordering check. -/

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
