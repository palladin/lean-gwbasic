import GWBasic.Proofs.Interactive.Format.Digits

/-! Composition rules for consecutive writes to the output area. -/

namespace GWBasic.Proofs.Interactive.Entry.Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open Packed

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
    (fit : a+bs.length ≤ 64700) (keep : ∀ r ∈ [XReg.X20,.X21], r ∉ rs := by decide) :
    Input i cs t := by
  have := h.lo
  have bound := h.hi
  exact ⟨(wr.reg _ (keep _ (by decide))).trans h.start,
    (wr.reg _ (keep _ (by decide))).trans h.stop,
    wr.preserve (by omega) h.buf (by rw [glyphs_length]; omega) (by omega),
    h.digits, h.lo, h.hi⟩

theorem Input.tail {c : Char} (h : Input i (c :: cs) s)
    (wr : Wrote s t a bs rs) (fit : a+bs.length ≤ 64700)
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

macro "emit_one " x:ident y:ident z:ident : tactic => `(tactic| (
  intro s a b pos fit val gas
  rw [internal ($x _), internal ($y _), internal ($z _)]
  simp [get_put, pos, small_mask fit, val, get_write]
  refine ⟨_, rfl, ⟨?_, ?_⟩⟩
  · refine Writes.after (Writes.before (Writes.byte (s := s.put .X27 (.ofNat 64 a)) b) ?_) ?_
    all_goals keep_registers
  · simp [get_put, get_write, BitVec.ofNat_add]))

verify_pc 9120 .. 9128
theorem emit9120 : Emit 9120 9132 .X0 := by emit_one at9120 at9124 at9128

verify_pc 9160 .. 9168
theorem emit9160 : Emit 9160 9172 .X0 := by emit_one at9160 at9164 at9168

verify_pc 9184 .. 9192
theorem emit9184 : Emit 9184 9196 .X0 := by emit_one at9184 at9188 at9192

verify_pc 9220 .. 9228
theorem emit9220 : Emit 9220 9232 .X0 := by emit_one at9220 at9224 at9228

verify_pc 9264 .. 9272
theorem emit9264 : Emit 9264 9276 .X0 := by emit_one at9264 at9268 at9272

verify_pc 9304 .. 9312
theorem emit9304 : Emit 9304 9316 .X0 := by emit_one at9304 at9308 at9312

verify_pc 9328 .. 9336
theorem emit9328 : Emit 9328 9340 .X0 := by emit_one at9328 at9332 at9336

verify_pc 9360 .. 9368
theorem emit9360 : Emit 9360 9372 .X0 := by emit_one at9360 at9364 at9368

verify_pc 9404 .. 9412
theorem emit9404 : Emit 9404 9416 .X0 := by emit_one at9404 at9408 at9412

verify_pc 9432 .. 9440
theorem emit9432 : Emit 9432 9444 .X22 := by emit_one at9432 at9436 at9440

end GWBasic.Proofs.Interactive.Entry.Format
