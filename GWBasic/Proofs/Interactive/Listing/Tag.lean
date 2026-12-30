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

verify_pc L.listBody .. L.listBody_48
verify_pc L.tryOctal .. L.tryOctal_4

def tagTests : List Test.Case :=
  [⟨.eq, 0, pc%L.listEol⟩, ⟨.eq, 28, pc%L.listInteger⟩, ⟨.eq, 29, pc%L.listSingle⟩, ⟨.eq, 31, pc%L.listDouble⟩,
   ⟨.eq, 12, pc%L.listBody_52⟩, ⟨.ne, 11, pc%L.listToken⟩]

theorem testTag : Test.Chain .X1 pc%L.tryOctal_8 pc%L.listBody_12 tagTests := by
  test_pair step%L.listBody_12 step%L.listBody_16 pc%L.listBody_20
  test_pair step%L.listBody_20 step%L.listBody_24 pc%L.listBody_28
  test_pair step%L.listBody_28 step%L.listBody_32 pc%L.listBody_36
  test_pair step%L.listBody_36 step%L.listBody_40 pc%L.listBody_44
  check_skip step%L.listBody_44 step%L.listBody_48 pc%L.tryOctal
  test_chain L.tryOctal to L.tryOctal_8

def numericEntry : Spec.Value → Int64
  | .integer _ => pc%L.listInteger
  | .single _ => pc%L.listSingle
  | .double _ => pc%L.listDouble

def tokenEntry : Token → Int64
  | .numeric v => numericEntry v
  | .hex => pc%L.listBody_52
  | .octal => pc%L.tryOctal_8
  | _ => pc%L.listToken

def entry (xs : Code) := xs.head?.elim (pc%L.listEol : Int64) tokenEntry

variable {s : Spec.State} {p : Spec.Cursor} {loc : Option Nat} {m : CPU.State}
  {gas stop n last : Nat} {xs : Code}

private theorem tagPC (ok : CodeOK xs) :
    Test.select pc%L.tryOctal_8 (CPU.widen (head xs)) tagTests = entry xs := by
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
      have test : ∀ b : UInt8, 32 ≤ b.toNat → Test.select pc%L.tryOctal_8 (CPU.widen b) tagTests = pc%L.listToken := by
        decide +kernel
      have char := ok c (by simp)
      exact test c.toNat.toUInt8 (by rw [Store.printable_byte char]; exact char.1)

theorem readTag (buf : Buffer stop xs m) (pos : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+15) pc%L.listBody m = segment g (entry xs) t ∧
      Frame m t scanRegs ∧ t.get .X4 = .ofNat 64 (address stop xs + 1) ∧ t.get .X1 = CPU.widen (head xs) := by
  have load : ∃ a : CPU.State, segment (gas+15) pc%L.listBody m = segment (gas+12) pc%L.listBody_12 a ∧
      Frame m a scanRegs ∧ a.get .X4 = .ofNat 64 (address stop xs + 1) ∧ a.get .X1 = CPU.widen (head xs) := by
    segment_pc L.listBody .. L.listBody_8
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, pos, BitVec.ofNat_add]
    · simp [get_put, read_put, pos, small_mask buf.fits, buf.read]
  obtain ⟨a, read, fr, idx, val⟩ := load
  obtain ⟨g, t, lo, keep, test⟩ := testTag.runSegment a gas
  rw [val, tagPC buf.ok] at test
  exact ⟨g, t, lo, read.trans test, fr.trans (keep.weaken (by decide)),
    (keep.reg _ (by decide)).trans idx, (keep.reg _ (by decide)).trans val⟩

abbrev Saved (s t : CPU.State) := Scratch 65408 s t (.X9 :: rowSaved)

def text (x : Token) (xs : Code) : String :=
  match x with
  | .char c => if c == ':' && xs.head? == some (.keyword .otherwise) then "" else String.singleton c
  | .keyword k => k.spelling ++ extra xs
  | .numeric v => v.magnitudeText true
  | .hex => "&H"
  | .octal => "&O"

theorem expand (x : Token) (xs : Code) :
    Spec.expand (x :: xs) = text x xs ++ Spec.expand xs := by
  rw [Spec.expand.eq_def]; cases x <;> rfl

def Written (m : CPU.State) (xs : Code) (stop reserve : Nat) (str : String) (run : Trace) :=
  ∃ g t, reserve ≤ g ∧ run = Trace.emit (encoded str) (segment g pc%L.listBody t) ∧
    Saved m t ∧ t.get .X4 = .ofNat 64 (address stop xs) ∧ Printable (encoded str)

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
