import GWBasic.Session.AArch64.Reader
import GWBasic.Session.Simulation

namespace GWBasic.Session.AArch64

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

private theorem clear_spec (buf : Buffer [] d.dmem) (fuel : 16 ≤ gas) :
    Matches Represents (clear prompt) (advance gas ⟨d, 0x534⟩) := by
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 3 := ⟨gas - 3, by omega⟩
  simp (config := {decide := true}) [clear, advance, callClear, clearDone]
  apply Matches.request; intro
  exact prompt_spec (d := link d 0x538) buf (by omega)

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
    Matches Represents (Session.cycle ⟨.startup, bytes⟩) (cycle ⟨d, 0x3e8⟩) := by
  have start (g : Nat) : advance (g + 2) ⟨d, 0x3e8⟩ =
      .impure .clearScreen fun _ => advance g ⟨link d 0x3ec, 0x3ec⟩ := by
    simp (config := {decide := true}) [advance, startClear]
  simp (config := {decide := true}) [cycle, Session.cycle]
  rw [show 11 * banner.length + 23 = 11 * banner.length + 21 + 2 by omega, start]
  apply Matches.request; intro
  exact banner_spec (h.preserve rfl rfl rfl) (Nat.le_refl _)

private def respond (cls : Bool) : Cycle State :=
  if cls then clear prompt else prompt

private theorem trailing_spec (h : Reader bytes d) (fuel : 8 * bytes.length + 26 ≤ gas) :
    Matches Represents (respond (Direct.skipSpaces bytes).isEmpty) (advance gas ⟨d, 0x520⟩) := by
  obtain ⟨t, n, r, arg, budget, step⟩ := skip_spaces .trailing h gas 18 (by omega)
  rw [Spaces.entry, Spaces.exit] at step
  rw [step]
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 2 := ⟨n - 2, by omega⟩
  generalize Direct.skipSpaces bytes = xs at arg r budget ⊢
  cases xs with
  | nil =>
    simp (config := {decide := true}) [respond, advance, trailEnd, trailClear, arg, firstCode]
    apply clear_spec
    · exact r.buffer
    · omega
  | cons b bs =>
    simp (config := {decide := true}) [respond, advance, trailEnd, trailClear, arg, firstCode,
      byte_ne_end]
    apply prompt_spec
    · exact r.buffer
    · omega

private theorem digit_spec (b : UInt8) (h : Reader bytes d) (arg : d.regs.X0 = b.toUInt64)
    (fuel : 8 * bytes.length + 32 ≤ gas) :
    Matches Represents
      (respond ((b == 48 || b == 50) && (Direct.skipSpaces bytes).isEmpty))
      (advance gas ⟨d, 0x508⟩) := by
  have zero := (by decide +kernel : ∀ b : UInt8, b.toUInt64 = 48 ↔ b = 48) b
  have one := (by decide +kernel : ∀ b : UInt8, b.toUInt64 = 49 ↔ b = 49) b
  have two := (by decide +kernel : ∀ b : UInt8, b.toUInt64 = 50 ↔ b = 50) b
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 2 := ⟨gas - 2, by omega⟩
  by_cases z : b = 48
  · simp (config := {decide := true}) [advance, cmpZero, ifZero, arg, z]
    apply trailing_spec
    · exact h.preserve rfl rfl rfl
    · omega
  simp (config := {decide := true}) [advance, cmpZero, ifZero, arg, zero, z]
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  by_cases o : b = 49
  · simp (config := {decide := true}) [advance, cmpOne, ifOne, arg, o, respond]
    apply prompt_spec
    · exact h.buffer
    · omega
  simp (config := {decide := true}) [advance, cmpOne, ifOne, arg, one, o]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_cases t : b = 50
  · simp (config := {decide := true}) [advance, cmpTwo, ifTwo, arg, t]
    apply trailing_spec
    · exact h.preserve rfl rfl rfl
    · omega
  · simp (config := {decide := true}) [advance, cmpTwo, ifTwo, arg, two, z, t, respond]
    apply prompt_spec
    · exact h.buffer
    · omega

private theorem mode_eq :
    Direct.clearsText (Direct.parseMode bytes) =
      match Direct.skipSpaces bytes with
      | [] => true
      | b :: rest => (b == 48 || b == 50) && (Direct.skipSpaces rest).isEmpty := by
  unfold Direct.parseMode
  cases Direct.skipSpaces bytes with
  | nil => rfl
  | cons b rest =>
    dsimp only
    cases (Direct.skipSpaces rest).isEmpty
    · simp [Direct.clearsText]
    · cases (b == 48 || b == 50) <;> cases (b == 49) <;> rfl

private theorem mode_spec (h : Reader bytes d) (fuel : 8 * bytes.length + 38 ≤ gas) :
    Matches Represents (respond (Direct.clearsText (Direct.parseMode bytes)))
      (advance gas ⟨d, 0x4f4⟩) := by
  obtain ⟨t, n, r, arg, budget, step⟩ := skip_spaces .mode h gas 30 (by omega)
  rw [Spaces.entry, Spaces.exit] at step
  rw [step, mode_eq]
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 2 := ⟨n - 2, by omega⟩
  generalize Direct.skipSpaces bytes = xs at arg r budget ⊢
  cases xs with
  | nil =>
    simp (config := {decide := true}) [respond, advance, modeEnd, modeClear, arg, firstCode]
    apply clear_spec
    · exact r.buffer
    · omega
  | cons b bs =>
    rw [List.length_cons] at budget
    simp (config := {decide := true}) [advance, modeEnd, modeClear, arg, firstCode, byte_ne_end]
    apply digit_spec
    · exact r.preserve rfl rfl rfl
    · exact arg
    · omega

private theorem end_spec (h : Reader bytes d) (fuel : 8 * bytes.length + 40 ≤ gas) :
    Matches Represents (respond (Direct.clearsText (Direct.parseEnd bytes)))
      (advance gas ⟨d, 0x4e0⟩) := by
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 8 := ⟨gas - 8, by omega⟩
  obtain ⟨t, r, arg, step⟩ := call_next h (g + 2) (endRead d) (by rw [decode_eq]; decide)
  rw [step]
  cases bytes with
  | nil =>
    simp (config := {decide := true}) [respond, advance, endCmp, endClear,
      arg, firstCode]
    apply clear_spec
    · exact r.buffer
    · omega
  | cons b bs =>
    rw [List.length_cons] at fuel
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
    have eq := (by decide +kernel : ∀ b : UInt8, b.toUInt64 = 32 ↔ b = 32) b
    by_cases blank : b = 32
    · simp (config := {decide := true}) [Direct.parseEnd, advance, endCmp, endClear,
        arg, firstCode, separatorCmp, separator, blank]
      apply mode_spec
      · exact r.preserve rfl rfl rfl
      · omega
    · simp (config := {decide := true}) [respond, Direct.parseEnd, advance, endCmp, endClear,
        arg, firstCode, byte_ne_end, separatorCmp, separator, eq, blank]
      apply prompt_spec
      · exact r.buffer
      · omega

/-- Relate each ASCII case-folding instruction to the two spellings of
one letter. The sentinel cannot match a letter. -/
private def letter (upper lower : UInt8) : List UInt8 → Bool
  | [] => false
  | b :: _ => b == upper || b == lower

private theorem ascii_c :
    (firstCode bytes ||| 32) = 99 ↔ letter 67 99 bytes = true := by
  cases bytes with
  | nil => decide
  | cons b _ => simp only [firstCode, letter]; revert b; decide +kernel

private theorem ascii_l :
    (firstCode bytes ||| 32) = 108 ↔ letter 76 108 bytes = true := by
  cases bytes with
  | nil => decide
  | cons b _ => simp only [firstCode, letter]; revert b; decide +kernel

private theorem ascii_s :
    (firstCode bytes ||| 32) = 115 ↔ letter 83 115 bytes = true := by
  cases bytes with
  | nil => decide
  | cons b _ => simp only [firstCode, letter]; revert b; decide +kernel

private def fromS (bs : List UInt8) :=
  letter 83 115 bs && Direct.clearsText (Direct.parseEnd bs.tail)
private def fromL (bs : List UInt8) := letter 76 108 bs && fromS bs.tail
private def fromC (bs : List UInt8) := letter 67 99 bs && fromL bs.tail

private theorem cls_eq :
    Direct.clearsText (Direct.parseCls bytes) = fromC (Direct.skipSpaces bytes) := by
  have guard (p : Bool) (cmd : Option Direct.ClsAction) :
      Direct.clearsText (if p then cmd else none) = (p && Direct.clearsText cmd) := by
    cases p <;> rfl
  unfold Direct.parseCls
  generalize Direct.skipSpaces bytes = xs
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [fromC, fromL, fromS, letter, guard, List.tail_cons, Bool.and_assoc,
      Bool.false_and, Bool.and_false] <;> rfl

private theorem after_letter {upper lower : UInt8} (hit : letter upper lower bytes = true) :
    bytes.length = bytes.tail.length + 1 := by
  cases bytes with
  | nil => contradiction
  | cons => rfl

private theorem s_spec (h : Reader bytes d) (fuel : 8 * bytes.length + 41 ≤ gas) :
    Matches Represents (respond (fromS bytes)) (advance gas ⟨d, 0x4d0⟩) := by
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 9 := ⟨gas - 9, by omega⟩
  obtain ⟨t, r, arg, step⟩ := call_next h (g + 3) (readS d) (by rw [decode_eq]; decide)
  rw [step]
  cases hit : letter 83 115 bytes with
  | false =>
    simp (config := {decide := true}) [fromS, respond, advance, foldS, cmpS, ifS, arg, ascii_s, hit]
    apply prompt_spec
    · exact r.buffer
    · omega
  | true =>
    simp (config := {decide := true}) [fromS, advance, foldS, cmpS, ifS, arg, ascii_s, hit]
    apply end_spec
    · exact r.preserve rfl rfl rfl
    · rw [after_letter hit] at fuel; omega

private theorem l_spec (h : Reader bytes d) (fuel : 8 * bytes.length + 42 ≤ gas) :
    Matches Represents (respond (fromL bytes)) (advance gas ⟨d, 0x4c0⟩) := by
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 9 := ⟨gas - 9, by omega⟩
  obtain ⟨t, r, arg, step⟩ := call_next h (g + 3) (readL d) (by rw [decode_eq]; decide)
  rw [step]
  cases hit : letter 76 108 bytes with
  | false =>
    simp (config := {decide := true}) [fromL, respond, advance, foldL, cmpL, ifL, arg, ascii_l, hit]
    apply prompt_spec
    · exact r.buffer
    · omega
  | true =>
    simp (config := {decide := true}) [fromL, advance, foldL, cmpL, ifL, arg, ascii_l, hit]
    apply s_spec
    · exact r.preserve rfl rfl rfl
    · rw [after_letter hit] at fuel; omega

private theorem cls_spec (h : Reader bytes d) (fuel : 8 * bytes.length + 53 ≤ gas) :
    Matches Represents (respond (Direct.clearsText (Direct.parseCls bytes)))
      (advance gas ⟨d, 0x4a8⟩) := by
  obtain ⟨t, n, r, arg, budget, step⟩ := skip_spaces .leading h gas 45 (by omega)
  rw [Spaces.entry, Spaces.exit] at step
  rw [step, cls_eq]
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 3 := ⟨n - 3, by omega⟩
  generalize Direct.skipSpaces bytes = xs at arg r budget ⊢
  cases hit : letter 67 99 xs with
  | false =>
    simp (config := {decide := true}) [fromC, respond, advance, foldC, cmpC, ifC, arg, ascii_c, hit]
    apply prompt_spec
    · exact r.buffer
    · omega
  | true =>
    simp (config := {decide := true}) [fromC, advance, foldC, cmpC, ifC, arg, ascii_c, hit]
    apply l_spec
    · exact r.preserve rfl rfl rfl
    · rw [after_letter hit] at budget; omega

/-- Dispatch reads the submitted line starting at the base of the editor
buffer. The editor bound supplies enough instructions for any line. -/
theorem ready_spec (h : Editor bytes d) :
    Matches Represents (Session.cycle ⟨.ready, bytes⟩) (cycle ⟨d, 0x4a4⟩) := by
  have start (g : Nat) : advance (g + 1) ⟨d, 0x4a4⟩ = advance g ⟨setScan d 0x600, 0x4a8⟩ := by
    simp (config := {decide := true}) [advance, dispatch]
  simp (config := {decide := true}) [cycle, Session.cycle]
  rw [show 8 * capacity + 64 = 8 * capacity + 63 + 1 by omega, start]
  apply cls_spec
  · exact h.reader rfl rfl rfl
  · have := h.bound; omega

end GWBasic.Session.AArch64
