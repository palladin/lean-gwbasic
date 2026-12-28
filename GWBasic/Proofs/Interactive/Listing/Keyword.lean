import GWBasic.Proofs.Interactive.Listing.Row
import GWBasic.Proofs.Interactive.Display.Check

/-! The table of comparisons in listKeywords is followed here in
machine order. The selected branch emits the source spelling. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line LineRef LineRange Workspace spaces)
open Store (start records first before after)
open Spec (Keyword Token)
open Display (Printable)
open Store (tag CodeOK)

namespace Listing

verify_pc 6196 .. 6200
verify_pc 6244
verify_pc 6248 .. 6252
verify_pc 6288
verify_pc 6292 .. 6296
verify_pc 6324
verify_pc 6328 .. 6332
verify_pc 6368
verify_pc 6372 .. 6376
verify_pc 6404
verify_pc 6408 .. 6412
verify_pc 6448
verify_pc 6452 .. 6456
verify_pc 6484
verify_pc 6488 .. 6492
verify_pc 6520
verify_pc 6524 .. 6528
verify_pc 6556
verify_pc 6560 .. 6564
verify_pc 6600
verify_pc 6604 .. 6608
verify_pc 6644
verify_pc 6648 .. 6652
verify_pc 6680
verify_pc 6684 .. 6688
verify_pc 6724
verify_pc 6728 .. 6732
verify_pc 6768
verify_pc 6772 .. 6776
verify_pc 6812
verify_pc 6816 .. 6820
verify_pc 6872

def keywords : List Test.Case := [
  ⟨.eq, 145, 6204⟩,
  ⟨.eq, 137, 6256⟩,
  ⟨.eq, 138, 6300⟩,
  ⟨.eq, 147, 6336⟩,
  ⟨.eq, 148, 6380⟩,
  ⟨.eq, 166, 6416⟩,
  ⟨.eq, 192, 6460⟩,
  ⟨.eq, 129, 6496⟩,
  ⟨.eq, 143, 6532⟩,
  ⟨.eq, 144, 6568⟩,
  ⟨.eq, 132, 6612⟩,
  ⟨.eq, 136, 6656⟩,
  ⟨.eq, 216, 6692⟩,
  ⟨.eq, 217, 6736⟩,
  ⟨.eq, 218, 6780⟩,
  ⟨.eq, 254, 6824⟩]

set_option maxHeartbeats 1500000 in
theorem testNames : Test.Chain .X1 6876 6196 keywords := by
  check_skip at6196 at6200 6248
  check_skip at6248 at6252 6292
  check_skip at6292 at6296 6328
  check_skip at6328 at6332 6372
  check_skip at6372 at6376 6408
  check_skip at6408 at6412 6452
  check_skip at6452 at6456 6488
  check_skip at6488 at6492 6524
  check_skip at6524 at6528 6560
  check_skip at6560 at6564 6604
  check_skip at6604 at6608 6648
  check_skip at6648 at6652 6684
  check_skip at6684 at6688 6728
  check_skip at6728 at6732 6772
  check_skip at6772 at6776 6816
  check_skip at6816 at6820 6876
  exact .nil

def namePC : Keyword → Int64
  | .print => 6204
  | .goTo => 6256
  | .run => 6300
  | .list => 6336
  | .new => 6380
  | .edit => 6416
  | .cls => 6460
  | .finish => 6496
  | .rem => 6532
  | .stop => 6568
  | .data => 6612
  | .letVar => 6656
  | .cint => 6692
  | .csng => 6736
  | .cdbl => 6780
  | .system => 6824

theorem keywordBytePC (k : Keyword) :
    Test.select 6876 (CPU.widen (keywordByte k)) keywords = namePC k := by
  cases k <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem charPC : ∀ b : UInt8, b.toNat ≤ 126 →
    Test.select 6876 (CPU.widen b) keywords = 6876 := by decide +kernel

def Spells (k : Keyword) := ∃ pc, Message (namePC k) pc (encoded k.spelling) ∧
  ∀ gas s, segment (gas+1) pc s = segment gas 6964 s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem spells (k : Keyword) : Spells k := by
  cases k with
  | print => exact ⟨6244, by emit_bytes, fun _ s => internal (at6244 s)⟩
  | goTo => exact ⟨6288, by emit_bytes, fun _ s => internal (at6288 s)⟩
  | run => exact ⟨6324, by emit_bytes, fun _ s => internal (at6324 s)⟩
  | list => exact ⟨6368, by emit_bytes, fun _ s => internal (at6368 s)⟩
  | new => exact ⟨6404, by emit_bytes, fun _ s => internal (at6404 s)⟩
  | edit => exact ⟨6448, by emit_bytes, fun _ s => internal (at6448 s)⟩
  | cls => exact ⟨6484, by emit_bytes, fun _ s => internal (at6484 s)⟩
  | finish => exact ⟨6520, by emit_bytes, fun _ s => internal (at6520 s)⟩
  | rem => exact ⟨6556, by emit_bytes, fun _ s => internal (at6556 s)⟩
  | stop => exact ⟨6600, by emit_bytes, fun _ s => internal (at6600 s)⟩
  | data => exact ⟨6644, by emit_bytes, fun _ s => internal (at6644 s)⟩
  | letVar => exact ⟨6680, by emit_bytes, fun _ s => internal (at6680 s)⟩
  | cint => exact ⟨6724, by emit_bytes, fun _ s => internal (at6724 s)⟩
  | csng => exact ⟨6768, by emit_bytes, fun _ s => internal (at6768 s)⟩
  | cdbl => exact ⟨6812, by emit_bytes, fun _ s => internal (at6812 s)⟩
  | system => exact ⟨6872, by emit_bytes, fun _ s => internal (at6872 s)⟩

theorem spelling_size (k : Keyword) : (encoded k.spelling).length ≤ 6 := by
  cases k <;> decide +kernel

theorem spelling_ok (k : Keyword) : Printable (encoded k.spelling) := by
  cases k <;> unfold Printable <;> decide +kernel

theorem writeName {s : CPU.State} {k : Keyword} (gas : Nat) (val : s.get .X1 = CPU.widen (keywordByte k)) :
    ∃ g t, gas ≤ g ∧ segment (gas+51) 6196 s =
      Trace.emit (encoded k.spelling) (segment g 6964 t) ∧ Frame s t [.X0, .X30] := by
  obtain ⟨g, a, lo, fr, test⟩ := testNames.runSegment s (gas+19)
  rw [val, keywordBytePC] at test
  obtain ⟨pc, msg, back⟩ := spells k
  have := spelling_size k
  obtain ⟨u, rfl⟩ : ∃ u, g = u+1+3*(encoded k.spelling).length :=
    ⟨g-(1+3*(encoded k.spelling).length), by omega⟩
  obtain ⟨t, keep, out⟩ := msg.segment a (u+1)
  exact ⟨u, t, by omega, test.trans (out.trans (by rw [back])), (fr.weaken (by decide)).trans keep⟩

end Listing

end GWBasic.Proofs.Interactive.Entry.Flow
