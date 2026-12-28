import GWBasic.Proofs.AArch64.Keyboard.Reader
import GWBasic.Proofs.Simulation

namespace GWBasic.AArch64.Keyboard

open GWBasic.Core
open GWBasic.Proofs
open GWBasic.Spec.Keyboard

open Kraken.AArch64 (MachineData MachineState)
open Instr

variable {bytes : List UInt8} {d : MachineData} {gas : Nat}

attribute [local simp] after decode_eq List.lookup_cons putReturn cmp_z clearReturn

@[local simp] private theorem link_X0 (d : MachineData) (a : Int64) :
    (link d a).regs.X0 = d.regs.X0 := rfl
@[local simp] private theorem set_X0 (d : MachineData) (v : UInt64) :
    (setX0 d v).regs.X0 = v := rfl
@[local simp] private theorem cmp_regs (d : MachineData) (x y : UInt64) :
    (cmp d x y).regs = d.regs := rfl

private theorem prompt_spec (buf : Buffer [] d.dmem) (fuel : 13 ≤ gas) :
    Matches Represents prompt (advance gas ⟨d, 0x400⟩) := by
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 13 := ⟨gas - 13, by omega⟩
  simp (config := {decide := true}) [prompt, output, advance,
    reset, letterO, echoO, letterK, echoK, promptCR, echoCR, promptLF, echoLF]
  iterate 4 (apply Matches.request; intro)
  exact .next ⟨rfl, Nat.zero_le _, rfl, buf⟩

private theorem banner_spec (h : Reader bytes d) (fuel : 11 * bytes.length + 21 ≤ gas) :
    Matches Represents (output bytes prompt) (advance gas ⟨d, 0x3ec⟩) := by
  induction bytes generalizing gas d with
  | nil =>
    obtain ⟨g, rfl⟩ : ∃ g, gas = g + 8 := ⟨gas - 8, by omega⟩
    obtain ⟨t, r, arg, step⟩ := call_next h (g + 2) (bannerRead d) (by rw [decode_eq]; decide)
    rw [step]
    simp (config := {decide := true}) [advance, bannerCmp, bannerEnd, arg, firstCode, output]
    apply prompt_spec
    · exact r.buffer
    · omega
  | cons b bs ih =>
    rw [List.length_cons] at fuel
    obtain ⟨g, rfl⟩ : ∃ g, gas = g + 11 := ⟨gas - 11, by omega⟩
    obtain ⟨t, r, arg, step⟩ := call_next h (g + 5) (bannerRead d) (by rw [decode_eq]; decide)
    rw [step]
    simp (config := {decide := true}) [advance, bannerCmp, bannerEnd, arg, firstCode,
      byte_ne_end, bannerEmit, bannerNext, output]
    apply Matches.request; intro
    apply ih
    · exact r.preserve rfl rfl rfl
    · omega

theorem startup_spec (h : Reader banner d) :
    Matches Represents (Spec.Keyboard.cycle ⟨.startup, bytes⟩) (cycle ⟨d, 0x3e8⟩) := by
  have start (g : Nat) : advance (g + 2) ⟨d, 0x3e8⟩ =
      .impure .clearScreen fun _ => advance g ⟨link d 0x3ec, 0x3ec⟩ := by
    simp (config := {decide := true}) [advance, startClear]
  simp (config := {decide := true}) [cycle, Spec.Keyboard.cycle]
  rw [show 11 * banner.length + 23 = 11 * banner.length + 21 + 2 by omega, start]
  apply Matches.request; intro
  exact banner_spec (h.preserve rfl rfl rfl) (Nat.le_refl _)

end GWBasic.AArch64.Keyboard
