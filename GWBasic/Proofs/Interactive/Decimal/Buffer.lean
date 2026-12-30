import GWBasic.Proofs.Interactive.Decimal.Conversion
import GWBasic.Proofs.Interactive.Packed.Pair

/-! Discard the tentative text, store the numeric tag and payload,
and return to the scanner with X3 just after the packed token. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {staged bs : List UInt8}

theorem rewind (h : Tape w n i xs (out ++ staged) target s)
    (pos : s.get .X23 = .ofNat 64 (61440 + out.length)) :
    Tape w n i xs out target (s.put .X3 (s.get .X23)) := by
  have space := h.space
  rw [List.length_append] at space
  refine ⟨h.toBase.keep rfl ?_, h.legal, h.bound, by omega, h.input,
    (bytesAt.append.mp h.staged).1, ?_, ?_, ?_⟩
  · intro r hr
    rw [get_put, ite_eq_right (by rintro rfl; revert hr; decide)]
  all_goals simp [get_put, h.source, pos, h.flag]

def storedByte (s : CPU.State) (a : Nat) (b : UInt8) :=
  (s.write (.ofNat 64 a) b).put .X3 (.ofNat 64 (a+1))

private theorem one_byte (h : Tape w n i xs out target s)
    (space : out.length + 1 + 9*xs.length ≤ 4095) (b : UInt8) :
    Tape w n i xs (out ++ [b]) target (storedByte s (61440+out.length) b) := by
  have size := h.bound
  unfold capacity at size
  have work := h.stored.scratch h.room (.inr (by omega)) b
  have input := h.input.write (a := 61440 + out.length) (b := b)
    (by simp; omega) h.room (.inr (by simp; omega))
  have limit : (storedByte s (61440+out.length) b).get .X11 =
      .ofNat 64 (1024 + Spec.used w.work.lines) := by simp [storedByte, get_put, get_write, h.limit]
  refine ⟨⟨transfer work rfl ?_ limit, limit, ?_, ?_, ?_,
    (h.protectedBytes.write (b := b) (Nat.le_trans w.low (by decide)) h.room (.inr (by have := w.low; omega))).same rfl, h.notVal⟩, h.legal, h.bound,
    by simpa using space, input, h.staged.push h.room b, ?_, ?_, ?_⟩
  all_goals simp [storedByte, get_put, get_write, h.direct, h.column, h.number, h.source, h.flag,
    Nat.add_assoc]

def untouched : List XReg := [.X9, .X11, .X24, .X13, .X7, .X2, .X12]

theorem fill_buffer (h : Tape w n i xs out target s)
    (space : out.length + bs.length + 9*xs.length ≤ 4095)
    (mem : t.mem = fill s.mem (61440+out.length) bs)
    (regs : ∀ r ∈ untouched, t.get r = s.get r)
    (dest : t.get .X3 = .ofNat 64 (61440+out.length+bs.length)) :
    Tape w n i xs (out ++ bs) target t := by
  induction bs generalizing s out with
  | nil =>
    rw [List.append_nil]
    refine h.keep mem ?_
    intro r hr
    by_cases three : r = .X3
    · subst r; exact dest.trans h.dest.symm
    · apply regs
      simp only [List.mem_cons, List.not_mem_nil, or_false, untouched, three, false_or] at hr ⊢
      exact hr
  | cons b bs ih =>
    rw [List.length_cons] at space
    have next := one_byte h (by omega) b
    rw [← List.singleton_append, ← List.append_assoc]
    refine ih next ?_ ?_ ?_ ?_
    · simp only [List.length_append, List.length_singleton]
      omega
    · rw [fill] at mem
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact mem
    · intro r hr
      have ne : XReg.X3 ≠ r := by rintro rfl; revert hr; decide
      rw [regs r hr, storedByte, get_put, ite_eq_right ne, get_write]
    · rw [List.length_cons] at dest
      rw [List.length_append, List.length_singleton,
        show 61440 + (out.length+1) + bs.length = 61440+out.length+(bs.length+1) by omega]
      exact dest

end Decimal
end_images

open AArch64
open Kraken.AArch64 (XReg)

namespace Decimal

variable {s : CPU.State}

def tagRegs : List XReg := [.X27, .X19, .X30]

theorem tag_call {a : Nat} (pos : s.get .X3 = .ofNat 64 a) (fits : a < 65536)
    (_ : s.get .X7 ≠ 65533#64) (gas : Nat) :
    ∃ t, Writes s t a [CPU.byte (s.get .X1)] tagRegs ∧ t.get .X19 = .ofNat 64 (a+1) ∧
      CPU.returnPC t .X30 = pc%L.emitLiteral_16 ∧ exec (gas+86) pc%L.emitLiteral s = exec (gas+2+Packed.payloadCost) pc%L.writePacked t := by
  scan_pc L.emitLiteral .. L.emitLiteral_12
  rw [pos, small_mask fits, get_put, ite_eq_left rfl, get_put, ite_eq_right (by decide)]
  refine ⟨_, ⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · rfl
  · intro r hr
    have ne (v : XReg) (mem : v ∈ tagRegs) : v ≠ r := by rintro rfl; contradiction
    simp [get_put, get_write, ne .X27 (by decide), ne .X19 (by decide), ne .X30 (by decide)]
  · simp [get_put, get_write, pos, BitVec.ofNat_add]
  · rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl

theorem after_payload (s : CPU.State) (gas : Nat) :
    exec (gas+2) pc%L.emitLiteral_16 s = exec gas pc%L.scan (s.put .X3 (s.get .X19)) := by
  scan_pc L.emitLiteral_16 .. L.emitLiteral_20

end Decimal

namespace Extended.Decimal

/- VAL returns directly. A command or an INPUT answer instead reaches
the common tag store and returns through X30 after the numeric write. -/
verify_text L.emitLiteral_24 .. L.emitLiteral_32

variable {s : CPU.State}

def tagRegs : List XReg := [.X0, .X27, .X19, .X30]

theorem tag_call {a : Nat} (pos : s.get .X3 = .ofNat 64 a) (fits : a < 65536)
    (regular : s.get .X7 ≠ 65533#64) (gas : Nat) :
    ∃ t, Writes s t a [CPU.byte (s.get .X1)] tagRegs ∧ t.get .X19 = .ofNat 64 (a+1) ∧
      CPU.returnPC t .X30 = textpc%L.emitLiteral_28 ∧ exec (gas+86) textpc%L.emitLiteral s = exec (gas+2+Packed.payloadCost) textpc%L.writePacked t := by
  scan_pc L.emitLiteral .. L.emitLiteral_8
  rw [ite_eq_right (by simp [compared_eq, get_put, regular])]
  scan_pc L.emitLiteral_12 .. L.emitLiteral_24
  simp only [get_compared, get_put, get_write, ite_true, reduceCtorEq, ite_false, pos, small_mask fits]
  refine ⟨_, ⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · rfl
  · intro r hr
    have ne (v : XReg) (mem : v ∈ tagRegs) : v ≠ r := by rintro rfl; contradiction
    simp [get_put, get_write, get_compared, ne .X0 (by decide), ne .X27 (by decide), ne .X19 (by decide), ne .X30 (by decide)]
  · simp [get_put, BitVec.ofNat_add]
  · rw [CPU.returnPC, get_put, ite_eq_left rfl]; rfl

theorem after_payload (s : CPU.State) (gas : Nat) :
    exec (gas+2) textpc%L.emitLiteral_28 s = exec gas textpc%L.scan (s.put .X3 (s.get .X19)) := by
  scan_pc L.emitLiteral_28 .. L.emitLiteral_32

end Extended.Decimal

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {staged bs : List UInt8}

/-- writePacked must respect the nonvolatile registers and return
the address immediately following the stored payload in X19. -/
def Payload (s : CPU.State) (bs : List UInt8) : Prop :=
  ∀ {a : Nat} {t}, a+bs.length ≤ 65536 → t.get .X19 = .ofNat 64 a →
    (∀ r ∉ tagRegs, t.get r = s.get r) → ∀ gas,
    ∃ g u, gas ≤ g ∧ Writes t u a bs Packed.clobbered ∧ u.get .X19 = .ofNat 64 (a+bs.length) ∧
      exec (gas+Packed.payloadCost) pc%L.writePacked t = exec g (CPU.returnPC t .X30) u

theorem emit_literal (h : Tape w n i xs out false s)
    (space : out.length + (b :: bs).length + 9*xs.length ≤ 4095)
    (tag : CPU.byte (s.get .X1) = b) (store : Payload s bs) (gas : Nat) :
    Reached w n xs (out ++ b :: bs) false pc%L.scan gas (exec (gas+86) pc%L.emitLiteral s) := by
  obtain ⟨t, start, pos, link, run⟩ := tag_call h.dest h.room (by rw [h.number]; exact h.notVal) gas
  have size := space
  rw [List.length_cons] at size
  obtain ⟨g, u, enough, write, last, go⟩ := store (by omega) pos start.reg (gas+2)
  rw [link] at go
  obtain ⟨l, rfl⟩ := splitGas g 2
  rw [run, go, after_payload]
  refine ⟨i, l, _, fill_buffer h space ?_ ?_ ?_, by omega, rfl⟩
  · rw [tag] at start
    change u.mem = _
    simp only [write.mem, start.mem, fill]
  · intro r hr
    have ne : XReg.X3 ≠ r := by rintro rfl; revert hr; decide
    rw [get_put, ite_eq_right ne]
    have preserve : ∀ q ∈ untouched, q ∉ Packed.clobbered ∧ q ∉ tagRegs := by decide
    exact (write.reg r (preserve r hr).1).trans (start.reg r (preserve r hr).2)
  · rw [get_put, ite_eq_left rfl, last, List.length_cons]
    rw [show 61440 + out.length + 1 + bs.length = 61440 + out.length + (bs.length+1) by omega]

theorem integer_payload (code : s.get .X15 = 2) (sign : s.get .X23 = 0)
    (low : (s.get .X17).toNat = num) (small : num < 32768) :
    Payload s (valueBytes (.integer num.toInt16)) := by
  have eq : num.toInt16.toUInt16.toNat = num := by
    simp [Nat.toInt16, Nat.mod_eq_of_lt (show num < 65536 by omega)]
  rw [valueBytes, eq]
  intro a t fits pos keep gas
  obtain ⟨u, write, last, run⟩ := Packed.write_integer pos fits
    ((keep _ (by decide)).trans code) ((keep _ (by decide)).trans sign) (gas+Packed.payloadCost-13-Packed.prefixCost)
  rw [keep _ (by decide), low] at write
  refine ⟨gas+Packed.payloadCost-13-Packed.prefixCost, u, by unfold Packed.prefixCost Packed.payloadCost; omega, write, last, ?_⟩
  rw [show gas+Packed.payloadCost = gas+Packed.payloadCost-13-Packed.prefixCost+13+Packed.prefixCost by unfold Packed.prefixCost Packed.payloadCost; omega]
  exact run

theorem integer_builder : IntegerBuilder := by
  intro w n i xs out staged s gas reserve num h start low small room fuel
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+86+6 := ⟨gas-92, by omega⟩
  scan_pc L.literalDefault_28 .. L.literalDefault_48
  have pos : (reset s).get .X23 = .ofNat 64 (61440 + out.length) := by
    simp [reset, get_put, start]
  have next := (((rewind h pos).put .X23 0).put .X15 2).put .X1 28
  refine ⟨_, ?_, rfl⟩
  change Reached w n xs (out ++ 28 :: valueBytes (.integer num.toInt16)) false pc%L.scan _ _
  have fit : out.length + (28 :: valueBytes (.integer num.toInt16)).length + 9*xs.length ≤
      4095 := by
    change out.length + 3 + _ ≤ _
    omega
  have store : Payload (((((reset s).put .X3 ((reset s).get .X23)).put .X23 0).put
      .X15 2).put .X1 28) (valueBytes (.integer num.toInt16)) :=
    integer_payload (by simp [get_put]) (by simp [get_put])
      (by simp [get_put, reset, low]) small
  obtain ⟨j, g, t, ready, enough, run⟩ :=
    emit_literal next fit (by rw [get_put, ite_eq_left rfl]; rfl) @store k
  exact ⟨j, g, t, ready, by omega, run⟩

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
