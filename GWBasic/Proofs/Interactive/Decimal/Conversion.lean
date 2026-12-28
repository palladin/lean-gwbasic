import GWBasic.Proofs.Interactive.Decimal.Select

/-! Interface to integer packing and floating-point conversion. The
decimal power is biased by 1024 while X8 still includes the dot.
A nonzero explicit exponent can require up to 86 scaling steps. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

open Spec.MBF (Precision)
open Spec.Tokenizer (Suffix suffix)
variable {reserve : Nat} {tail : List UInt8} {wide : Bool} {z : Int}

def Written (w : Spec.Workspace) (n : Nat) (out tail : List UInt8) (reserve : Nat)
    (answer : Spec.Value × Bool) (run : Cycle Model.State) : Prop :=
  ∃ rest, Reached w n tail (out ++ tokenBytes (.numeric answer.1)) false pc%L.scan
    (reserve + 4 + allowance tail) rest ∧ run = if answer.2 then warning rest else rest

theorem Written.emit {run} {ending : Suffix}
    (result : Written w n out tail reserve (value p ds ending) run)
    (source : suffix (chars xs) = (ending, chars tail)) (len : tail.length ≤ xs.length) :
    Emitted w n out xs.length reserve (literal p ds xs) run := by
  obtain ⟨rest, reached, eq⟩ := result
  refine ⟨_, tail, _, rest, len, ?_, reached, eq⟩
  rw [literal, source]

def conversionCost (z : Int) (places : Nat) :=
  1100 + 37 * (if z = 0 then places else 86)

def IntegerBuilder : Prop :=
  ∀ {w n i tail out staged s gas reserve num},
    Tape w n i tail (out ++ staged) false (reset s) →
    s.get .X23 = .ofNat 64 (61440 + out.length) → (s.get .X17).toNat = num → num < 32768 →
    out.length + 9 + 9 * tail.length ≤ 9 * capacity →
    reserve + 4 + allowance tail + 1100 ≤ gas →
    Written w n out tail reserve (.integer num.toInt16, false) (exec gas pc%L.literalDefault_28 s)

def FloatBuilder : Prop :=
  ∀ {w n i tail out staged s gas reserve num z prec places},
    Tape w n i tail (out ++ staged) false (reset s) →
    s.get .X23 = .ofNat 64 (61440 + out.length) →
    Coefficient (s.get .X17) (s.get .X21) num →
    s.get .X8 = .ofNat 64 places → places ≤ 256 →
    s.get .X15 = widthCode prec → s.get .X16 = bias z →
    out.length + 9 + 9 * tail.length ≤ 9 * capacity →
    reserve + 4 + allowance tail + conversionCost z (places-1) ≤ gas →
    Written w n out tail reserve (Spec.MBF.decimal prec num (z - (↑(places-1) : Int)))
      (exec gas pc%L.buildFloat s)

structure Builders : Prop where
  integer : IntegerBuilder
  float : FloatBuilder

theorem places_eq (p : Part) (ds : List UInt8) : places p ds - 1 = fractional p ds := by
  cases p <;> simp [places, fractional]

theorem places_bound (fields : Registers i out p ds s) (size : i ≤ 255) :
    places p ds ≤ 256 := by
  have bound := fields.size
  cases p <;> simp [raw, places] at bound ⊢ <;> omega

theorem saved_size (ready : Tape w n i xs out target (reset s)) : i ≤ 255 := by
  have := ready.bound
  unfold capacity at this
  omega

theorem auto_float (build : FloatBuilder) (h : Tape w n i tail (out ++ stage p ds) false (reset s))
    (fields : Registers i out p ds s) (code : s.get .X15 = widthCode (wideType wide))
    (power : s.get .X16 = bias z) (room : out.length + 9 + 9*tail.length ≤ 9*capacity)
    (fuel : reserve + 4 + allowance tail + conversionCost z (fractional p ds) + 4 ≤ gas) :
    Written w n out tail reserve (Spec.MBF.decimal ((expType wide).getD (auto p ds))
      (magnitude p ds) (z - fractional p ds)) (exec gas pc%L.autoPrecision s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  obtain ⟨g, t, enough, run, fr, prec⟩ := auto_precision fields (saved_size h) code k
  rw [run, ← places_eq]
  have coeff : Coefficient (t.get .X17) (t.get .X21) (magnitude p ds) := by
    rw [fr.reg _ (by decide), fr.reg _ (by decide)]; exact fields.value
  exact build (reset_keep h fr) ((fr.reg _ (by decide)).trans fields.start)
    coeff ((fr.reg _ (by decide)).trans fields.point) (places_bound fields (saved_size h))
    prec ((fr.reg _ (by decide)).trans power) room (by rw [places_eq]; omega)

theorem default_value (p : Part) (ds : List UInt8) : value p ds {} =
    if integer p ds then (.integer (magnitude p ds).toInt16, false)
    else Spec.MBF.decimal (auto p ds) (magnitude p ds) (0 - fractional p ds) := by
  by_cases small : coefficient (chars (raw p ds)) < 32768 <;>
    simp [value, integer, magnitude, small]

theorem default_number (build : Builders)
    (h : Tape w n i tail (out ++ stage p ds) false (reset s)) (fields : Registers i out p ds s)
    (code : s.get .X15 = 4) (power : s.get .X16 = 1024)
    (room : out.length + 9 + 9*tail.length ≤ 9*capacity)
    (fuel : reserve + 4 + allowance tail + 1120 + 37*fractional p ds ≤ gas) :
    Written w n out tail reserve (value p ds {}) (exec gas pc%L.literalDefault s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 7
  obtain ⟨g, t, enough, fr, run⟩ := choose_format fields (saved_size h) k
  rw [run, default_value]
  have regs := fields.frame fr
  have ready := reset_keep h fr
  split
  · rename_i yes
    have small : magnitude p ds < 32768 := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
    have exactVal := regs.value.exact (Nat.lt_trans small (by decide))
    have low : (t.get .X17).toNat = magnitude p ds := by
      unfold magnitude at small ⊢
      omega
    exact build.integer ready regs.start low small room (by omega)
  · exact auto_float (wide := false) (z := 0) build.float ready regs
      ((fr.reg _ (by decide)).trans code) ((fr.reg _ (by decide)).trans power) room
      (by simp [conversionCost]; omega)

theorem force_value (p : Part) (ds : List UInt8) (wide : Bool) :
    value p ds {force := some (wideType wide)} =
      Spec.MBF.decimal (wideType wide) (magnitude p ds) (0 - fractional p ds) := by
  simp [value, magnitude]

theorem force_number (build : FloatBuilder)
    (h : Tape w n i (b :: tail) (out ++ stage p ds) false s) (fields : Registers i out p ds s)
    (code : s.get .X15 = widthCode (wideType wide)) (power : s.get .X16 = 1024)
    (room : out.length + 9 + 9*tail.length ≤ 9*capacity)
    (fuel : reserve + 4 + allowance tail + 1120 + 37*fractional p ds ≤ gas) :
    Written w n out tail reserve (value p ds {force := some (wideType wide)}) (exec gas pc%L.forcePrecision s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 2
  let t := s.put .X4 (s.get .X2 + 1)
  have fr : Frame s t [.X4] := Frame.refl.put (by decide)
  have regs := fields.frame fr
  rw [force_value, ← places_eq]
  execute_pc L.forcePrecision .. L.forcePrecision_4
  exact build (z := 0) (mark_next h) regs.start regs.value regs.point
    (places_bound regs (saved_size (mark_next h) |> Nat.le_trans (Nat.le_succ i)))
    ((fr.reg _ (by decide)).trans code) ((fr.reg _ (by decide)).trans power)
    room (by rw [places_eq]; simp [conversionCost]; omega)

theorem exponent_value (p : Part) (ds : List UInt8) (wide : Bool) (z : Int) :
    value p ds {power := z, exp := true, force := expType wide} =
      Spec.MBF.decimal ((expType wide).getD (auto p ds)) (magnitude p ds)
        (z - fractional p ds) := by
  simp [value, magnitude]

theorem exponent_number (build : FloatBuilder)
    (h : Tape w n i (b :: tail) (out ++ stage p ds) false s) (fields : Registers i out p ds s)
    (code : s.get .X15 = widthCode (wideType wide))
    (src : suffix (chars xs) =
      let (z, rest) := Spec.Tokenizer.exponent (chars tail)
      ({power := z, exp := true, force := expType wide}, rest))
    (len : tail.length ≤ xs.length)
    (room : out.length + 9 + 9*tail.length ≤ 9*capacity)
    (fuel : reserve + 4 + allowance tail + 5900 + 37*fractional p ds ≤ gas) :
    Emitted w n out xs.length reserve (literal p ds xs) (exec gas pc%L.exponentStart s) := by
  obtain ⟨after, j, g, t, z, size, source, enough, ready, regs, prec, power, run⟩ :=
    read_exponent h fields code (reserve+4+5850+37*fractional p ds) (gas := gas) (by omega)
  rw [source] at src
  rw [run]
  refine Written.emit (tail := after) ?_ src (by omega)
  rw [exponent_value]
  apply auto_float build ready regs prec power (by omega)
  unfold capacity at enough
  unfold conversionCost
  split <;> omega

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
