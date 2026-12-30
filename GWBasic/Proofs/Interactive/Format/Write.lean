import GWBasic.Proofs.Interactive.Format.Digits

/-! Composition rules for consecutive writes to the output area. -/

namespace GWBasic.Proofs.Interactive.Entry

open Lean Elab Tactic Parser.Tactic in
elab "emit_one " x:term:max y:term:max z:term:max : tactic => do
  let step := mkIdent `internal
  let emit := mkIdent `Writes.after
  evalTactic (← `(tactic| (
    intro s a b pos fit val gas
    rw [$step ($x _), $step ($y _), $step ($z _)]
    simp [get_put, pos, small_mask fit, val, get_write]
    refine ⟨_, rfl, ⟨?_, ?_⟩⟩
    · refine $emit (Writes.before (Writes.byte (s := s.put .X27 (.ofNat 64 a)) b) ?_) ?_
      all_goals keep_registers
    · simp [get_put, get_write, BitVec.ofNat_add])))

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

open Display (Printable digit)
variable {n k i : Nat} {cs : List Char}

variable {a : Nat} {b : UInt8} {bs : List UInt8} {rs : List XReg}

structure Wrote (s t : CPU.State) (a : Nat) (bs : List UInt8) (regs : List XReg)
    : Prop extends Writes s t a bs regs where
  endAt : t.get .X19 = .ofNat 64 (a+bs.length)

namespace Wrote

variable {u : CPU.State} {ys : List UInt8}

theorem before (w : Wrote t u a bs rs) (fr : Frame s t rs) :
    Wrote s u a bs rs := ⟨w.toWrites.before fr, w.endAt⟩

theorem after (w : Wrote s t a bs rs) (fr : Frame t u rs)
    (endAt : u.get .X19 = t.get .X19) : Wrote s u a bs rs :=
  ⟨w.toWrites.after fr, endAt.trans w.endAt⟩

theorem join (w : Wrote s t a bs rs) (v : Wrote t u (a+bs.length) ys rs) :
    Wrote s u a (bs ++ ys) rs :=
  ⟨w.toWrites.join v.toWrites, by rw [v.endAt, List.length_append, Nat.add_assoc]⟩

theorem weaken {more : List XReg} (w : Wrote s t a bs rs) (sub : rs ⊆ more) :
    Wrote s t a bs more := ⟨w.toWrites.weaken sub, w.endAt⟩

theorem nil (fr : Frame s t rs) (pos : t.get .X19 = .ofNat 64 a) :
    Wrote s t a [] rs := ⟨Writes.nil fr, pos⟩

end Wrote

theorem Input.written (h : Input i cs s) (wr : Wrote s t a bs rs)
    (fit : a+bs.length ≤ 65472) (keep : ∀ r ∈ [XReg.X20,.X21], r ∉ rs := by decide) :
    Input i cs t := by
  have := h.lo
  have bound := h.hi
  exact ⟨(wr.reg _ (keep _ (by decide))).trans h.start,
    (wr.reg _ (keep _ (by decide))).trans h.stop,
    wr.preserve (by omega) h.buf (by rw [glyphs_length]; omega) (by omega),
    h.digits, h.lo, h.hi⟩

theorem Input.tail {c : Char} (h : Input i (c :: cs) s)
    (wr : Wrote s t a bs rs) (fit : a+bs.length ≤ 65472)
    (start : t.get .X20 = .ofNat 64 (i+1)) (keep : XReg.X21 ∉ rs := by decide) :
    Input (i+1) cs t := by
  have := h.lo
  have bound := h.hi
  rw [List.length_cons] at bound
  refine ⟨start, ?_, wr.preserve (by omega) (bytesAt.cons.mp h.buf).2 (by rw [glyphs_length]; omega)
    (by omega), h.digits.sub (by simp), by omega, by omega⟩
  rw [wr.reg _ keep, h.stop, List.length_cons, show i+(cs.length+1) = i+1+cs.length by omega]

abbrev byteRegs : List XReg := [.X19,.X27]

def Emit (pc next : Int64) (r : XReg) : Prop :=
  ∀ {s : CPU.State} {a : Nat} {b : UInt8}, s.get .X19 = .ofNat 64 a → a < 65536 →
    CPU.byte (s.get r) = b → ∀ gas : Nat,
    ∃ t, segment (gas+3) pc s = segment gas next t ∧ Wrote s t a [b] byteRegs

verify_pc L.fixedPad .. L.fixedPad_8
theorem emit9120 : Emit pc%L.fixedPad pc%L.fixedPad_12 .X0 := by emit_one step%L.fixedPad step%L.fixedPad_4 step%L.fixedPad_8

verify_pc L.fixedFraction_8 .. L.fixedFraction_16
theorem emit9160 : Emit pc%L.fixedFraction_8 pc%L.fixedFraction_20 .X0 := by emit_one step%L.fixedFraction_8 step%L.fixedFraction_12 step%L.fixedFraction_16

verify_pc L.leadingZeros_8 .. L.leadingZeros_16
theorem emit9184 : Emit pc%L.leadingZeros_8 pc%L.leadingZeros_20 .X0 := by emit_one step%L.leadingZeros_8 step%L.leadingZeros_12 step%L.leadingZeros_16

verify_pc L.formatZero_8 .. L.formatZero_16
theorem emit9220 : Emit pc%L.formatZero_8 pc%L.formatSuffix .X0 := by emit_one step%L.formatZero_8 step%L.formatZero_12 step%L.formatZero_16

verify_pc L.appendSuffix .. L.appendSuffix_8
theorem emit9264 : Emit pc%L.appendSuffix pc%L.formatDone .X0 := by emit_one step%L.appendSuffix step%L.appendSuffix_4 step%L.appendSuffix_8

verify_pc L.scientific_16 .. L.scientific_24
theorem emit9304 : Emit pc%L.scientific_16 pc%L.scientific_28 .X0 := by emit_one step%L.scientific_16 step%L.scientific_20 step%L.scientific_24

verify_pc L.scientific_40 .. L.scientific_48
theorem emit9328 : Emit pc%L.scientific_40 pc%L.scientific_52 .X0 := by emit_one step%L.scientific_40 step%L.scientific_44 step%L.scientific_48

verify_pc L.writeMarker .. L.writeMarker_8
theorem emit9360 : Emit pc%L.writeMarker pc%L.writeMarker_12 .X0 := by emit_one step%L.writeMarker step%L.writeMarker_4 step%L.writeMarker_8

verify_pc L.expSign .. L.expSign_8
theorem emit9404 : Emit pc%L.expSign pc%L.expSign_12 .X0 := by emit_one step%L.expSign step%L.expSign_4 step%L.expSign_8

verify_pc L.expSign_28 .. L.expSign_36
theorem emit9432 : Emit pc%L.expSign_28 pc%L.expSign_40 .X22 := by emit_one step%L.expSign_28 step%L.expSign_32 step%L.expSign_36

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
