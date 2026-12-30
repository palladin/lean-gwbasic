import GWBasic.Proofs.Text.Layout
import GWBasic.Proofs.AArch64.Transition

/-! Run shared blocks of the interpreter with the existing symbolic CPU.
A boundary records the exact gas and CPU state. Reaching a boundary
leaves the rest of the physical machine execution to the caller. -/

namespace GWBasic.Proofs.Text.Block

open Core AArch64 ImageIndex
open Kraken.AArch64 (MachineState MachineData)

structure Represents (s : CPU.State) (t : MachineState) : Prop where
  state : CPU.Represents s t
  safe : CPU.Safe code.code.size s

theorem single {s s' : CPU.State} {t : MachineState} {e : Event}
    (rep : Represents s t) (ordinary : s.pc ≠ pollPC)
    (step : CPU.transition .terminal code s = .ok (e,s')) :
    ∃ t', Console.transition .terminal code poll t = .ok (e,t') ∧
      Represents s' t' ∧ CPU.PreservesUpper t.data t'.data := by
  obtain ⟨h, hs⟩ := rep
  unfold CPU.transition at step
  cases fetch : code.code[index s.pc]? with
  | none => rw [fetch] at step; contradiction
  | some ins =>
    rw [fetch] at step
    cases instruction : CPU.rule code.labels code.code.size (index s.pc) ins with
    | none => simp [instruction] at step
    | some spec =>
      have bound : code.code.size < 65536 := by rw [size]; decide
      obtain ⟨u, action, next, kept, safe⟩ := spec.correct s t.data h.data hs bound rfl
      have actual : Machine.step code t = .ok u := by
        have same : (⟨t.data, s.pc⟩ : MachineState) = t := by rw [← h.pc]
        rw [same] at action
        simpa [Machine.step, h.pc, fetch] using action
      have byte : t.data.regs.X0.toUInt8 = CPU.byte (s.get .X0) := by
        rw [← h.data.vars]; rfl
      simp only [instruction, pure, Except.pure] at step
      cases step
      refine ⟨u, ?_, ⟨next, safe⟩, kept⟩
      simp only [Console.transition, h.pc, poll_eq, beq_eq_false_iff_ne.mpr ordinary,
        Bool.false_eq_true, ↓reduceIte, byte]
      change ((Machine.step code t).bind fun u =>
        .ok (observe .terminal code s.pc (CPU.byte (s.get .X0)), u)) = _
      rw [actual]
      rfl

structure Boundary where
  gas : Nat
  cpu : CPU.State

abbrev Trace := Cycle Boundary

def stop (gas : Nat) (s : CPU.State) : Trace := .pure (.next ⟨gas, s⟩)

/-- A proof region selects its exit instructions and the memory bytes
that every step must preserve. The checks are part of the proof only. -/
structure Region where
  cut : Int64 → Bool
  protect : Nat → Prop := fun _ => False

def Kept (region : Region) (s t : CPU.State) : Prop :=
  ∀ i, region.protect i → t.read (.ofNat 64 i) = s.read (.ofNat 64 i)

theorem Kept.refl (region : Region) (s : CPU.State) : Kept region s s :=
  fun _ _ => rfl

theorem Kept.trans {region s t u} (a : Kept region s t) (b : Kept region t u) :
    Kept region s u := fun i h => (b i h).trans (a i h)

open scoped Classical in
/-- The symbolic pass stops before a requested PC, the keyboard poll,
an instruction outside the shared subset or an unhandled effect.
Such stops require the full remaining CPU execution, including the
instruction at the stopping PC. -/
noncomputable def run (region : Region) : Nat → CPU.State → Trace
  | 0, s => stop 0 s
  | g+1, s =>
    if region.cut s.pc || s.pc == pollPC then stop (g+1) s else
    match CPU.transition .terminal code s with
    | .ok (.internal, u) =>
      if Kept region s u then run region g u else stop (g+1) s
    | .ok (.write b, u) =>
      if Kept region s u then .impure (.writeByte b) fun _ => run region g u else stop (g+1) s
    | _ => stop (g+1) s

def physical (gas : Nat) (m : MachineState) : Cycle State :=
  advance (Console.transition .terminal code poll) accept State.running
    (fun t => {t with pc := offset 1}) Console.supply gas none m

theorem physical_eq (gas : Nat) (m : MachineState) :
    Console.cycle .terminal gas (.running none m) = physical gas m := by
  unfold Console.cycle
  rw [linked]
  rfl

inductive Realizes (region : Region) (src : CPU.State) (d : MachineData) :
    Trace → Cycle State → Prop where
  | atBoundary {s t g} (rep : Represents s t) (kept : CPU.PreservesUpper d t.data)
      (low : Kept region src s) :
      Realizes region src d (stop g s) (physical g t)
  | write {b x y} (rest : Realizes region src d x y) :
      Realizes region src d (.impure (.writeByte b) fun _ => x) (.impure (.writeByte b) fun _ => y)

theorem sound (region : Region) (g : Nat) {s t src} {d : MachineData}
    (rep : Represents s t) (kept : CPU.PreservesUpper d t.data) (low : Kept region src s) :
    Realizes region src d (run region g s) (physical g t) := by
  induction g generalizing s t with
  | zero => exact .atBoundary rep kept low
  | succ g ih =>
    rw [run]
    split
    · exact .atBoundary rep kept low
    · rename_i continues
      have ne : s.pc ≠ pollPC := by simpa [Bool.or_eq_true] using
        (fun h : (s.pc == pollPC) = true => continues (by simp [h]))
      split
      · rename_i u action
        split
        · rename_i saved
          obtain ⟨v, actual, next, frame⟩ := single rep ne action
          rw [physical, advance, actual]
          exact ih next (kept.trans frame) (low.trans saved)
        · exact .atBoundary rep kept low
      · rename_i b u action
        split
        · rename_i saved
          obtain ⟨v, actual, next, frame⟩ := single rep ne action
          rw [physical, advance, actual]
          exact .write (ih next (kept.trans frame) (low.trans saved))
        · exact .atBoundary rep kept low
      · exact .atBoundary rep kept low

theorem reaches {region g s t left dst}
    (rep : Represents s t) (path : run region g s = stop left dst) :
    ∃ u, Represents dst u ∧ CPU.PreservesUpper t.data u.data ∧ Kept region s dst ∧
      Console.cycle .terminal g (.running none t) =
        Console.cycle .terminal left (.running none u) := by
  have real := sound region g rep (.refl _) (.refl _ _)
  rw [path] at real
  rw [physical_eq]
  generalize physical g t = y at real ⊢
  cases real with
  | atBoundary rep kept low => exact ⟨_, rep, kept, low, (physical_eq ..).symm⟩

end GWBasic.Proofs.Text.Block
