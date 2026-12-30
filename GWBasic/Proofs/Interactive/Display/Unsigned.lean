import GWBasic.Proofs.Interactive.Display.WriteDigit

/-! The unsigned and digits entry points share the same digit loop.
PRINT already knows the width when it calls digits. -/

namespace GWBasic.Proofs.Interactive.Entry.Display

display_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.unsigned .. L.digits

abbrev printRegs : List XReg := [.X0, .X16, .X21, .X22, .X28, .X30]
abbrev unsignedRegs : List XReg := [.X0, .X6, .X16, .X20, .X21, .X22, .X28, .X30]

variable {s : CPU.State} {n k : Nat}

theorem digits (gas : Nat) (small : n ≤ 65535) (w : Width n k) (bound : k ≤ 4)
    (value : s.get .X16 = .ofNat 64 n) (p : s.get .X21 = .ofNat 64 (10^k)) :
    ∃ t, segment (gas+2+9*(k+1)) pc%L.digits s =
        Trace.emit (encoded (toString n)) (segment gas (CPU.returnPC s .X30) t) ∧ Frame s t printRegs := by
  let a := s.put .X28 (s.get .X30)
  have fr : Frame s a [.X28] := Frame.refl.put (by decide)
  obtain ⟨t, run, keep⟩ := writeDigit gas small bound ((fr.reg _ (by decide)).trans value)
    ((fr.reg _ (by decide)).trans p)
  have link : CPU.returnPC a .X28 = CPU.returnPC s .X30 := by simp [a, CPU.returnPC, get_put]
  rw [link, ← w.bytes] at run
  rw [show gas+2+9*(k+1) = gas+1+9*(k+1)+1 by omega]
  exact ⟨_, (internal (step%L.digits _)).trans run, (fr.weaken (by decide)).trans (keep.weaken (by decide))⟩

theorem unsigned (gas reserve : Nat) (budget : reserve + 76 ≤ gas) (small : n ≤ 65535)
    (value : s.get .X16 = .ofNat 64 n) :
    ∃ g t, reserve ≤ g ∧ segment gas pc%L.unsigned s =
        Trace.emit (encoded (toString n)) (segment g (CPU.returnPC s .X30) t) ∧
      Frame s t unsignedRegs := by
  obtain ⟨k, bound, width⟩ := digits16 small
  obtain ⟨m, rfl⟩ : ∃ m, gas = m+1+9*(k+1)+1+7+5*k+2 :=
    ⟨gas-(20+14*k), by omega⟩
  let a := (s.put .X28 (s.get .X30)).put .X30 pc%L.unsigned_8
  have fr : Frame s a [.X28, .X30] := by unfold a; keep_registers
  obtain ⟨b, measured, keep, _, power⟩ := measure small width bound ((fr.reg _ (by decide)).trans value)
    (m+1+9*(k+1)+1)
  have link : CPU.returnPC a .X30 = pc%L.unsigned_8 := by
    unfold a CPU.returnPC; rw [get_put, ite_eq_left rfl]; rfl
  rw [link] at measured
  obtain ⟨t, printed, keep'⟩ := writeDigit m small bound
    ((keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans value)) power
  have back : CPU.returnPC b .X28 = CPU.returnPC s .X30 := by
    rw [CPU.returnPC, keep.reg _ (by decide)]
    simp [a, CPU.returnPC, get_put]
  rw [back, ← width.bytes] at printed
  refine ⟨m, t, by omega, ?_,
    ((fr.weaken (by decide)).trans (keep.weaken (by decide))).trans (keep'.weaken (by decide))⟩
  exact (internal (step%L.unsigned _)).trans ((internal (step%L.unsigned_4 _)).trans
    (measured.trans ((internal (step%L.unsigned_8 _)).trans printed)))

end_images

end GWBasic.Proofs.Interactive.Entry.Display
