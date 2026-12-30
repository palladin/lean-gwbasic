import GWBasic.Proofs.Text.Listing.Buffer
import GWBasic.Proofs.Text.Packed

/-! Inspect one token. Only the tag is consumed. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

abbrev scanRegs : List XReg := [.X27, .X1, .X4]

local macro "read_pair " x:term:max y:term:max next:term:max : tactic => `(tactic| (
  refine Test.Checks.cons (next := $next) ?_ ?_
  · intro gas s
    rw [more ($x _), more ($y _)]
    rfl))

local macro "read_skip " x:term:max y:term:max next:term:max : tactic => `(tactic| (
  refine Test.Checks.cons (next := $next) ?_ ?_
  · intro gas s
    rw [more ($x _), more ($y _)]
    exact congrArg (fun pc => exec gas pc _) (Display.swap _ _ _)))

verify_text L.listBody .. L.listBody_48
verify_text L.tryOctal .. L.tryOctal_4

def tagTests : List Test.Case :=
  [⟨.eq, 0, textpc%L.listEol⟩, ⟨.eq, 28, textpc%L.listInteger⟩, ⟨.eq, 29, textpc%L.listSingle⟩, ⟨.eq, 31, textpc%L.listDouble⟩,
   ⟨.eq, 12, textpc%L.listBody_52⟩, ⟨.ne, 11, textpc%L.listToken⟩]

theorem testTag : Test.Chain .X1 textpc%L.tryOctal_8 textpc%L.listBody_12 tagTests := by
  read_pair textstep%L.listBody_12 textstep%L.listBody_16 textpc%L.listBody_20
  read_pair textstep%L.listBody_20 textstep%L.listBody_24 textpc%L.listBody_28
  read_pair textstep%L.listBody_28 textstep%L.listBody_32 textpc%L.listBody_36
  read_pair textstep%L.listBody_36 textstep%L.listBody_40 textpc%L.listBody_44
  read_skip textstep%L.listBody_44 textstep%L.listBody_48 textpc%L.tryOctal
  scan_chain L.tryOctal to L.tryOctal_8

def numericEntry : Spec.Value → Int64
  | .integer _ => textpc%L.listInteger
  | .single _ => textpc%L.listSingle
  | .double _ => textpc%L.listDouble

def tokenEntry : Token → Int64
  | .numeric v => numericEntry v
  | .hex => textpc%L.listBody_52
  | .octal => textpc%L.tryOctal_8
  | _ => textpc%L.listToken

def entry (xs : Code) := xs.head?.elim (textpc%L.listEol : Int64) tokenEntry


private theorem tagPC (ok : CodeOK xs) :
    Test.select textpc%L.tryOctal_8 (CPU.widen (head xs)) tagTests = entry xs := by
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
      have test : ∀ b : UInt8, 32 ≤ b.toNat → Test.select textpc%L.tryOctal_8 (CPU.widen b) tagTests = textpc%L.listToken := by
        decide +kernel
      have char := ok c (by simp)
      exact test c.toNat.toUInt8 (by rw [printable_byte char]; exact char.1)

theorem readTag (buf : Buffer stop xs m) (pos : m.get .X4 = .ofNat 64 (address stop xs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+15) textpc%L.listBody m = segment g (entry xs) t ∧
      Frame m t scanRegs ∧ t.get .X4 = .ofNat 64 (address stop xs + 1) ∧ t.get .X1 = CPU.widen (head xs) := by
  have load : ∃ a : CPU.State, segment (gas+15) textpc%L.listBody m = segment (gas+12) textpc%L.listBody_12 a ∧
      Frame m a scanRegs ∧ a.get .X4 = .ofNat 64 (address stop xs + 1) ∧ a.get .X1 = CPU.widen (head xs) := by
    scan_segment L.listBody .. L.listBody_8
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, pos, BitVec.ofNat_add]
    · simp [get_put, read_put, pos, small_mask buf.fits, buf.read]
  obtain ⟨a, read, fr, idx, val⟩ := load
  obtain ⟨g, t, lo, keep, test⟩ := testTag.runSegment a gas
  rw [val, tagPC buf.tokens.ok] at test
  exact ⟨g, t, lo, read.trans test, fr.trans (keep.weaken (by decide)),
    (keep.reg _ (by decide)).trans idx, (keep.reg _ (by decide)).trans val⟩



end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
