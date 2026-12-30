import GWBasic.Proofs.Text.Listing.EditCommand
import GWBasic.Proofs.Text.Listing.Range

/-! The two hyphen checks and the three end-of-argument checks
in the physical LIST parser. -/

namespace GWBasic.Proofs.Text.Control.Bounds

open Path
open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (lower upperBound split_cons split_spaces)
open Interactive.Entry.Flow.Listing (respond parser readHigh readLow readTail finish minus noDash startLow)
open Spec (LineRange LineRef)
open Spec.Parser (lineRange lineRef)
open Control.Editing (boundary decision)
open Interactive.Entry.Test (Checks)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {r : Fragment} {xs ys : Code} {pc dst : Int64} {P : Invariant}

verify_text L.list .. L.listArgument_36
verify_text L.listFirst .. L.listFirst_16
verify_text L.listRange .. L.rangeArgument_20
verify_text L.rangeLast .. L.listBegin_24

theorem drop : Drop Path.region textpc%L.list textpc%L.listArgument := by
  constructor
  · intro gas s;exact more (textstep%L.list s)
  · change SpaceLoop exec textpc%L.listSpaceBeforeRange textpc%L.listArgument
    space_steps more (textstep%L.listSpaceBeforeRange) (textstep%L.listSpaceBeforeRange_4)
      (textstep%L.listSpaceBeforeRange_8) (textstep%L.listSpaceBeforeRange_12)
      (textstep%L.listSpaceBeforeRange_16) (textstep%L.listSpaceBeforeRange_20)

theorem dash : Drop Path.region textpc%L.listRange textpc%L.rangeArgument := by
  constructor
  · intro gas s;exact more (textstep%L.listRange s)
  · change SpaceLoop exec textpc%L.rangeSpace textpc%L.rangeArgument
    space_steps more (textstep%L.rangeSpace) (textstep%L.rangeSpace_4)
      (textstep%L.rangeSpace_8) (textstep%L.rangeSpace_12)
      (textstep%L.rangeSpace_16) (textstep%L.rangeSpace_20)

theorem emptyCheck : Checks exec .X1 textpc%L.listArgument_32 textpc%L.listArgument_8
    (boundary textpc%L.listBegin) := by text_chain L.listArgument_8 to L.listArgument_32

theorem highCheck : Checks exec .X1 textpc%L.rangeArgument_24 textpc%L.rangeArgument
    (boundary textpc%L.listBegin) := by text_chain L.rangeArgument to L.rangeArgument_24

theorem endCheck : Checks exec .X1 textpc%L.listBegin_24 textpc%L.listBegin
    (boundary textpc%L.listStart) := by text_chain L.listBegin to L.listBegin_24

def hyphen := [Interactive.Entry.Test.Case.mk .eq 45 textpc%L.listRange]

theorem leadingDash : Checks exec .X1 textpc%L.listArgument_40 textpc%L.listArgument_32 hyphen := by
  text_chain L.listArgument_32 to L.listArgument_40

theorem middleDash : Checks exec .X1 textpc%L.listFirst_12 textpc%L.listFirst_4 hyphen := by
  text_chain L.listFirst_4 to L.listFirst_12

theorem selectDash (dst : Int64) (b : UInt8) :
    Interactive.Entry.Test.select dst (CPU.widen b) hyphen =
      if b = 45 then textpc%L.listRange else dst := by
  have cmp : (CPU.widen b == 45) = true ↔ b = 45 := by
    rw [beq_iff_eq]; exact Interactive.Entry.Scan.byte_eq (v := 45)
  simp only [hyphen,Interactive.Entry.Test.select,Interactive.Entry.Test.Case.holds,cmp]

structure Endpoints (w : Spec.Workspace) (s : CPU.State) (r : LineRange) : Prop where
  lo : s.get .X7 = .ofNat 64 (lower w r.first)
  hi : s.get .X8 = .ofNat 64 (upperBound w r.last)
  small : lower w r.first ≤ 65529
  bound : upperBound w r.last ≤ 65529

theorem Endpoints.keep {rs : List XReg} {range : LineRange} (p : Endpoints w s range)
    (fr : Frame s t rs) (lo : XReg.X7 ∉ rs := by decide) (hi : XReg.X8 ∉ rs := by decide) :
    Endpoints w t range := ⟨(fr.reg _ lo).trans p.lo,(fr.reg _ hi).trans p.hi,p.small,p.bound⟩

end GWBasic.Proofs.Text.Control.Bounds
