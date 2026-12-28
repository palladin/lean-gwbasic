import GWBasic.Proofs.Interactive.Listing.Spacing
import GWBasic.Proofs.Interactive.Display.Scratch

/-! Inspect one token and consume just its tag. The payload, if any,
starts at the updated address in X4. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

verify_pc 6096 .. 6144
verify_pc 6168 .. 6172

def tagTests : List Test.Case :=
  [⟨.eq, 0, 7072⟩, ⟨.eq, 28, 6888⟩, ⟨.eq, 29, 6916⟩, ⟨.eq, 31, 6924⟩,
   ⟨.eq, 12, 6148⟩, ⟨.ne, 11, 6196⟩]

theorem testTag : Test.Chain .X1 6176 6108 tagTests := by
  test_pair at6108 at6112 6116
  test_pair at6116 at6120 6124
  test_pair at6124 at6128 6132
  test_pair at6132 at6136 6140
  check_skip at6140 at6144 6168
  test_chain 6168 to 6176

def numericEntry : Spec.Value → Int64
  | .integer _ => 6888
  | .single _ => 6916
  | .double _ => 6924

def tokenEntry : Token → Int64
  | .numeric v => numericEntry v
  | .hex => 6148
  | .octal => 6176
  | _ => 6196

def entry (xs : Code) := xs.head?.elim (7072 : Int64) tokenEntry

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

private theorem tagPC (ok : CodeOK xs) :
    Test.select 6176 (CPU.widen (head xs)) tagTests = entry xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head_cons]
    change Test.select _ _ _ = tokenEntry x
    cases x with
    | numeric v => cases v <;> rfl
    | hex | octal => rfl
    | keyword k => cases k <;> decide +kernel
    | char c =>
      have test : ∀ b : UInt8, 32 ≤ b.toNat → Test.select 6176 (CPU.widen b) tagTests = 6196 := by
        decide +kernel
      have char := ok c (by simp)
      exact test c.toNat.toUInt8 (by rw [Store.printable_byte char]; exact char.1)

theorem readTag (buf : Buffer stop xs m) (pos : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+15) 6096 m = segment g (entry xs) t ∧
      Frame m t scanRegs ∧ t.get .X4 = .ofNat 64 (address stop xs + 1) ∧ t.get .X1 = CPU.widen (head xs) := by
  have load : ∃ a : CPU.State, segment (gas+15) 6096 m = segment (gas+12) 6108 a ∧
      Frame m a scanRegs ∧ a.get .X4 = .ofNat 64 (address stop xs + 1) ∧ a.get .X1 = CPU.widen (head xs) := by
    segment_pc 6096 .. 6104
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, pos, BitVec.ofNat_add]
    · simp [get_put, read_put, pos, small_mask buf.fits, buf.read]
  obtain ⟨a, read, fr, idx, val⟩ := load
  obtain ⟨g, t, lo, keep, test⟩ := testTag.runSegment a gas
  rw [val, tagPC buf.ok] at test
  exact ⟨g, t, lo, read.trans test, fr.trans (keep.weaken (by decide)),
    (keep.reg _ (by decide)).trans idx, (keep.reg _ (by decide)).trans val⟩

abbrev Saved (s t : CPU.State) := Scratch 64512 s t (.X9 :: rowSaved)

def text (x : Token) (xs : Code) : String :=
  match x with
  | .char c => String.singleton c
  | .keyword k => k.spelling ++ extra xs
  | .numeric v => v.magnitudeText true
  | .hex => "&H"
  | .octal => "&O"

theorem expand (x : Token) (xs : Code) :
    Spec.expand (x :: xs) = text x xs ++ Spec.expand xs := by
  rw [Spec.expand.eq_def]; cases x <;> rfl

def Written (m : CPU.State) (xs : Code) (stop reserve : Nat) (str : String) (run : Trace) :=
  ∃ g t, reserve ≤ g ∧ run = Trace.emit (encoded str) (segment g 6096 t) ∧
    Saved m t ∧ t.get .X4 = .ofNat 64 (address stop xs) ∧ Printable (encoded str)

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
