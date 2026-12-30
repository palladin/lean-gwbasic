import GWBasic.Proofs.Interactive.Recognize

/-! The second spelling of GOTO is tried only after all ordinary
keywords fail. X20 looks ahead, leaving the true cursor X2 untouched
until both letters and the boundary test have succeeded. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

/- The comparison for GO follows the final reserved word of each image. -/
namespace Names

verify_pc L.scan_after_MOD .. L.scan_after_MOD_48
verify_pc L.scan_after_MOD_52 .. L.goSpaces_20

abbrev goSuffix : Int64 := pc%L.scan_after_MOD_52
abbrev goCursor : Int64 := pc%L.scan_after_MOD_68
abbrev goPeek : Int64 := pc%L.scan_after_MOD_60
abbrev goStep52 := step%L.scan_after_MOD_52
abbrev goStep56 := step%L.scan_after_MOD_56
abbrev goStep60 := step%L.scan_after_MOD_60
abbrev goStep64 := step%L.scan_after_MOD_64
abbrev goStep68 := step%L.scan_after_MOD_68

theorem compareGO : Compare pc%L.scan_after_MOD goSuffix pc%L.scan [71, 79] :=
  verify_compare L.scan_after_MOD 2

end Names

namespace Extended.Names

verify_text L.scan_after_OR .. L.scan_after_OR_48
verify_text L.scan_after_OR_52 .. L.goSpaces_20

abbrev goSuffix : Int64 := textpc%L.scan_after_OR_52
abbrev goCursor : Int64 := textpc%L.scan_after_OR_68
abbrev goPeek : Int64 := textpc%L.scan_after_OR_60
abbrev goStep52 := textstep%L.scan_after_OR_52
abbrev goStep56 := textstep%L.scan_after_OR_56
abbrev goStep60 := textstep%L.scan_after_OR_60
abbrev goStep64 := textstep%L.scan_after_OR_64
abbrev goStep68 := textstep%L.scan_after_OR_68

theorem compareGO : Compare textpc%L.scan_after_OR goSuffix textpc%L.scan [71, 79] :=
  verify_text_compare L.scan_after_OR 2

end Extended.Names

both_images
namespace Names

verify_pc L.foldT .. L.expectO_8
verify_pc L.expectO_12 .. L.checkGotoSuffix_20
verify_pc L.wideGoto .. L.wideGoto_20
verify_pc L.scanTarget

namespace Go

def raw (out : List UInt8) := out ++ [71, 79]

structure Probe (w : Environment) (n i : Nat) (xs out : List UInt8) (target : Bool)
    (k : Nat) (rest : List UInt8) (s : CPU.State) : Prop
    extends Tape w n i xs (raw out) target s where
  start : s.get .X14 = .ofNat 64 (61440 + out.length)
  cursor : s.get .X20 = .ofNat 64 (i + k)
  ahead : bytesAt s (i+k) (rest ++ [0])
  len : k + rest.length = xs.length
  suffix : rest <:+ xs

variable {w : Environment} {n i k : Nat} {xs out rest : List UInt8} {b : UInt8}
  {target : Bool} {s : CPU.State}

theorem Probe.keep {t} (h : Probe w n i xs out target k rest s)
    (ok : Tape w n i xs (raw out) target t) (mem : t.mem = s.mem)
    (start : t.get .X14 = s.get .X14) (pos : t.get .X20 = s.get .X20) :
    Probe w n i xs out target k rest t :=
  ⟨ok, start.trans h.start, pos.trans h.cursor, h.ahead.same mem, h.len, h.suffix⟩

theorem Probe.advance (h : Probe w n i xs out target k (b :: rest) s) :
    Probe w n i xs out target (k+1) rest (s.put .X20 (s.get .X20 + 1)) := by
  refine ⟨h.toTape.put .X20 _, ?_, ?_, ?_, ?_, (List.suffix_cons _ _).trans h.suffix⟩
  · rw [get_put, ite_eq_right (by decide), h.start]
  · rw [get_put, ite_eq_left rfl, h.cursor, ← Nat.add_assoc, BitVec.ofNat_add (x := i+k)]; rfl
  · rw [← Nat.add_assoc]; exact (bytesAt.cons.mp h.ahead).2
  · have := h.len; rw [List.length_cons] at this; omega

def read20 (s : CPU.State) :=
  let p := mask (s.get .X20)
  (s.put .X27 p).put .X1 (CPU.widen (s.read p))

theorem Probe.read (h : Probe w n i xs out target k rest s) :
    Probe w n i xs out target k rest (read20 s) ∧
      (read20 s).get .X1 = CPU.widen (rest.headD 0) := by
  have fits := h.bound
  have := h.len
  unfold capacity at fits
  have val : s.read (.ofNat 64 (i+k)) = rest.headD 0 := by
    have mem := h.ahead
    cases rest with
    | nil => exact (bytesAt.cons.mp mem).1
    | cons => exact (bytesAt.cons.mp mem).1
  refine ⟨h.keep ((h.toTape.put .X27 _).put .X1 _) rfl ?_ ?_, ?_⟩
  · simp [read20, get_put]
  · simp [read20, get_put]
  · simp only [read20, get_put, ite_true, h.cursor, small_mask (show i+k < 65536 by omega), val]

theorem Probe.peek (h : Probe w n i xs out target k rest s) :
    Probe w n i xs out target k rest (peek20 s 32) ∧
      (peek20 s 32).get .X1 = CPU.widen (rest.headD 0) :=
  ⟨⟨h.read.1.toTape.cmp .X1 _, h.read.1.start, h.read.1.cursor, h.ahead, h.len, h.suffix⟩, h.read.2⟩

private theorem read_space (s : CPU.State) (gas : Nat) :
    exec (gas+4) pc%L.goSpaces s =
      exec gas (if !(peek20 s 32).equal then pc%L.foldT else pc%L.goSpaces_16) (peek20 s 32) := by
  rw [more (step%L.goSpaces _), more (step%L.goSpaces_4 _), get_put, ite_eq_left rfl,
    read_put, more (step%L.goSpaces_8 _), more (step%L.goSpaces_12 _)]
  rfl

theorem spaces (count : Nat) (h : Probe w n i xs out target k (List.replicate count 32 ++ rest) s)
    (first : rest.headD 0 ≠ 32) (gas : Nat) :
    ∃ t, Probe w n i xs out target (k+count) rest t ∧ t.get .X1 = CPU.widen (rest.headD 0) ∧
      exec (gas + 4 + count * 6) pc%L.goSpaces s = exec gas pc%L.foldT t := by
  induction count generalizing k s with
  | zero =>
    rw [List.replicate_zero, List.nil_append] at h
    have off : (!(peek20 s 32).equal) = true := by
      change (!((peek20 s 32).get .X1 == 32)) = true
      rw [h.peek.2, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact fun eq => first (byte_eq.mp eq)
    exact ⟨_, h.peek.1, h.peek.2, (read_space s gas).trans (by rw [ite_eq_left off])⟩
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append] at h
    have on_ : (peek20 s 32).equal = true := beq_iff_eq.mpr h.peek.2
    rw [Nat.succ_mul, ← Nat.add_assoc (gas+4), read_space, on_, ite_eq_right (by decide),
      more (step%L.goSpaces_16 _), more (step%L.goSpaces_20 _), show k + a.succ = k+1+a by omega]
    exact ih h.peek.1.advance

theorem firstByte (h : Candidate w n i xs out [71, 79] target s) (gas : Nat) :
    ∃ t, Tape w n i xs (raw out) target t ∧
      Probe w n i xs out target 0 xs (t.put .X20 (t.get .X2)) ∧
      exec (gas + 4) goSuffix s = exec gas (if xs.headD 0 = 32 then goCursor else pc%L.scan) t := by
  let t := compared (loaded s) .X1 32
  have ready := h.toTape.load.cmp .X1 32
  refine ⟨t, ready, ⟨ready.put .X20 _, ?_, ?_, h.input, Nat.zero_add _, ⟨[], rfl⟩⟩, ?_⟩
  · simp [t, loaded, get_compared, get_put, h.start]
  · rw [get_put, ite_eq_left rfl]; exact ready.source
  · have test : t.equal = true ↔ xs.headD 0 = 32 := by
      change ((loaded s).get .X1 == 32) = true ↔ _
      rw [loaded_byte h.toTape, beq_iff_eq]; exact byte_eq (v := 32)
    rw [more (goStep52 _), more (goStep56 _), get_put, ite_eq_left rfl, read_put]
    change exec (gas+2) goPeek (loaded s) = _
    rw [more (goStep60 _), more (goStep64 _)]
    change exec gas (if !t.equal then pc%L.scan else goCursor) t = _
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, test, ite_not]

end Go
end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
