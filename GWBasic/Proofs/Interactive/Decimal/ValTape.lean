import GWBasic.Proofs.Interactive.Decimal.Mantissa

/-! VAL uses the same decimal recognizer with a byte string of arbitrary content.
Its digit writes are confined to [63600, 63855), between the current BASIC
statement and the operator stack. The line number is saved on the native stack. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

abbrev stagingBase : Nat := 61440
abbrev inputRegs : List Kraken.AArch64.XReg := [.X9, .X11, .X24, .X13, .X7, .X2, .X3, .X12]

end GWBasic.Proofs.Interactive.Entry.Scan

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Decimal.Val

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)

variable {s t : CPU.State} {b : UInt8} {xs out ds : List UInt8}
  {n i gas reserve : Nat} {target : Bool}

abbrev Environment := CPU.State
abbrev stagingBase : Nat := 63600
abbrev inputRegs : List XReg := [.X9, .X10, .X11, .X24, .X13, .X7, .X2, .X3, .X12]
abbrev saved : List XReg := [.X9, .X10, .X11, .X24, .X13]

structure Kept (s t : CPU.State) : Prop where
  low : ∀ {i bs}, bytesAt s i bs → i + bs.length ≤ stagingBase → bytesAt t i bs
  high : ∀ {i bs}, bytesAt s i bs → 64000 ≤ i → i + bs.length ≤ 65536 → bytesAt t i bs
  reg : ∀ r ∈ saved, t.get r = s.get r

structure Tape (w : Environment) (n i : Nat) (xs out : List UInt8)
    (target : Bool) (s : CPU.State) : Prop where
  kept : Kept w s
  mark : s.get .X7 = 65533
  bound : i + xs.length ≤ capacity
  fit : out.length + xs.length ≤ 255
  input : bytesAt s i (xs ++ [0])
  source : s.get .X2 = .ofNat 64 i
  dest : s.get .X3 = .ofNat 64 (stagingBase + out.length)
  flag : s.get .X12 = mode target

variable {w : Environment}

theorem Tape.space (h : Tape w n i xs out target s) : out.length + 9 * xs.length ≤ 4095 := by
  have := h.fit;omega

theorem Tape.room (h : Tape w n i xs out target s) : stagingBase + out.length < 65536 := by
  have := h.fit;unfold stagingBase;omega

theorem Tape.keep (h : Tape w n i xs out target s) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ inputRegs, t.get r = s.get r) : Tape w n i xs out target t := by
  refine ⟨⟨fun buf hi => (h.kept.low buf hi).same mem,
    fun buf lo hi => (h.kept.high buf lo hi).same mem,?_⟩,
    (keep _ (by decide)).trans h.mark,h.bound,h.fit,h.input.same mem,
    (keep _ (by decide)).trans h.source,(keep _ (by decide)).trans h.dest,(keep _ (by decide)).trans h.flag⟩
  intro r hr
  exact (keep r ((by decide : saved ⊆ inputRegs) hr)).trans (h.kept.reg r hr)

theorem Tape.put (h : Tape w n i xs out target s) (r : XReg) (value : Word)
    (free : r ∉ inputRegs := by decide) : Tape w n i xs out target (s.put r value) := by
  refine h.keep rfl ?_
  intro q hq
  rw [get_put, ite_eq_right (show r ≠ q from fun eq => free (eq.symm ▸ hq))]

theorem Tape.cmp (h : Tape w n i xs out target s) (r : XReg) (v : Word) :
    Tape w n i xs out target (compared s r v) := h.keep rfl (fun _ _ => rfl)

theorem Tape.advance (h : Tape w n i (b :: xs) out target s) :
    Tape w n (i+1) xs out target (s.put .X2 (s.get .X2 + 1)) := by
  have bound := h.bound
  have space := h.fit
  rw [List.length_cons] at bound space
  refine ⟨⟨h.kept.low,h.kept.high,?_⟩,?_,by omega,by omega,(bytesAt.cons.mp h.input).2,?_,?_,?_⟩
  · intro r hr
    rw [get_put,ite_eq_right (by rintro rfl;revert hr;decide),h.kept.reg r hr]
  all_goals simp [get_put, h.mark, h.source, h.dest, h.flag, BitVec.ofNat_add]

theorem Tape.load (h : Tape w n i xs out target s) :
    Tape w n i xs out target (loaded s) := (h.put .X27 _).put .X1 _

theorem Tape.here (h : Tape w n i xs out target s) :
    mask (.ofNat 64 i) = .ofNat 64 i ∧ s.read (.ofNat 64 i) = xs.headD 0 := by
  have bound := h.bound
  unfold capacity at bound
  refine ⟨small_mask (by omega), ?_⟩
  have input := h.input
  cases xs <;> exact (bytesAt.cons.mp input).1

theorem loaded_byte (h : Tape w n i xs out target s) :
    (loaded s).get .X1 = CPU.widen (xs.headD 0) := by
  simp [loaded, get_put, h.source, h.here.1, h.here.2]

def push (s : CPU.State) (i : Nat) (out : List UInt8) (v : UInt8) :=
  let p := BitVec.ofNat 64 (stagingBase + out.length)
  (((s.put .X27 p).write p v).put .X2 (.ofNat 64 (i + 1))).put .X3
    (.ofNat 64 (stagingBase + out.length + 1))

theorem Tape.push (h : Tape w n i (b :: xs) out target s) (v : UInt8) :
    Tape w n (i + 1) xs (out ++ [v]) target (Val.push s i out v) := by
  have len := h.bound
  have space := h.fit
  simp only [List.length_cons,capacity] at len space
  have room := h.room
  have input := (bytesAt.cons.mp h.input).2
  refine ⟨⟨?_,?_,?_⟩,?_,by unfold capacity;omega,by simp;omega,
    input.write (by simp;omega) room (.inr (by simp;unfold stagingBase;omega)),?_,?_,?_⟩
  · intro j bs buf hi
    exact (h.kept.low buf hi).write (by unfold stagingBase at hi;omega) room (.inr (by omega))
  · intro j bs buf lo hi
    exact (h.kept.high buf lo hi).write hi room (.inl (by unfold stagingBase;omega))
  · intro r hr
    have ne : r ≠ .X2 ∧ r ≠ .X3 ∧ r ≠ .X27 := by
      exact (by decide : ∀ r ∈ saved, r ≠ .X2 ∧ r ≠ .X3 ∧ r ≠ .X27) r hr
    simp [Val.push,get_put,get_write,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2,h.kept.reg r hr]
  all_goals simp [Val.push,get_put,get_write,h.mark,h.flag,Nat.add_assoc]

theorem rewind {staged} (h : Tape w n i xs (out ++ staged) target s)
    (pos : s.get .X23 = .ofNat 64 (stagingBase + out.length)) :
    Tape w n i xs out target (s.put .X3 (s.get .X23)) := by
  have fit := h.fit
  rw [List.length_append] at fit
  refine ⟨⟨h.kept.low,h.kept.high,?_⟩,?_,h.bound,by omega,h.input,?_,?_,?_⟩
  · intro r hr
    rw [get_put,ite_eq_right (by rintro rfl;revert hr;decide),h.kept.reg r hr]
  all_goals simp [get_put,h.mark,h.source,pos,h.flag]

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Decimal.Val
