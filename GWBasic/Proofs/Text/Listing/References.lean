import GWBasic.Proofs.Text.Control.Path

/-! The three copies of the reference parser in LIST and EDIT. -/

namespace GWBasic.Proofs.Text.Control.Path

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

def refTests (dot bad : Int64) : List Interactive.Entry.Test.Case := [⟨.eq, 46, dot⟩, ⟨.lt, 48, bad⟩, ⟨.ge, 58, bad⟩]

theorem ref_select (dot bad read : Int64) (b : UInt8) :
    Interactive.Entry.Test.select read (CPU.widen b) (refTests dot bad) =
    if b = 46 then dot else if digit b then read else bad := by
  have isDot : (CPU.widen b == 46) = true ↔ b = 46 := by
    rw [beq_iff_eq]; exact Interactive.Entry.Scan.byte_eq (v := 46)
  have d : ∀ b : UInt8, digit b ↔ (48 ≤ CPU.widen b ∧ ¬58 ≤ CPU.widen b) := by decide +kernel
  simp only [Interactive.Entry.Test.select, Interactive.Entry.Test.Case.holds, refTests, isDot, d]
  simp [BitVec.le_def]
  split
  · rfl
  · split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

structure RefCode (pc bad dst : Int64) (dot read : Int64) : Prop where
  test : Interactive.Entry.Test.Checks exec .X1 read pc (refTests dot bad)
  current : ∀ g s, exec (g+1) dot s = exec g (dot+4) (s.put .X17 (s.get .X9))
  skip : Drop region (dot+4) dst
  bl : ∀ s, Block.atInstruction read s = .ok (.internal,located textpc%L.readLineNumber
    (s.put .X30 (read+4).toUInt64.toBitVec))
  ordinary : read ≠ ImageIndex.pollPC
  cut : Reference.region.cut (read+4) = true
  finish : ∀ g s, exec (g+1) (read+4) s = exec g dst s


verify_text L.editArgument_24 .. L.editCurrentSpace_20

theorem editRef : RefCode textpc%L.editArgument_24 textpc%L.illegal textpc%L.editSuffix textpc%L.editCurrent textpc%L.editArgument_48 := by
  refine ⟨?_,fun _ s => more (textstep%L.editCurrent s),?_,textstep%L.editArgument_48,
    by decide +kernel,by decide +kernel,fun _ s => more (textstep%L.editArgument_52 s)⟩
  · text_chain L.editArgument_24 to L.editArgument_48
  · constructor
    · intro gas s;exact more (textstep%L.editCurrent_4 s)
    · change SpaceLoop exec textpc%L.editCurrentSpace textpc%L.editSuffix
      space_steps more (textstep%L.editCurrentSpace) (textstep%L.editCurrentSpace_4)
        (textstep%L.editCurrentSpace_8) (textstep%L.editCurrentSpace_12)
        (textstep%L.editCurrentSpace_16) (textstep%L.editCurrentSpace_20)

verify_text L.listArgument_40 .. L.listCurrentSpace_20

theorem firstRef : RefCode textpc%L.listArgument_40 textpc%L.syntax textpc%L.listFirst textpc%L.listCurrent textpc%L.listArgument_64 := by
  refine ⟨?_,fun _ s => more (textstep%L.listCurrent s),?_,textstep%L.listArgument_64,
    by decide +kernel,by decide +kernel,fun _ s => more (textstep%L.listArgument_68 s)⟩
  · text_chain L.listArgument_40 to L.listArgument_64
  · constructor
    · intro gas s;exact more (textstep%L.listCurrent_4 s)
    · change SpaceLoop exec textpc%L.listCurrentSpace textpc%L.listFirst
      space_steps more (textstep%L.listCurrentSpace) (textstep%L.listCurrentSpace_4)
        (textstep%L.listCurrentSpace_8) (textstep%L.listCurrentSpace_12)
        (textstep%L.listCurrentSpace_16) (textstep%L.listCurrentSpace_20)

verify_text L.rangeArgument_24 .. L.rangeCurrentSpace_20

theorem lastRef : RefCode textpc%L.rangeArgument_24 textpc%L.syntax textpc%L.rangeLast textpc%L.rangeCurrent textpc%L.rangeArgument_48 := by
  refine ⟨?_,fun _ s => more (textstep%L.rangeCurrent s),?_,textstep%L.rangeArgument_48,
    by decide +kernel,by decide +kernel,fun _ s => more (textstep%L.rangeArgument_52 s)⟩
  · text_chain L.rangeArgument_24 to L.rangeArgument_48
  · constructor
    · intro gas s;exact more (textstep%L.rangeCurrent_4 s)
    · change SpaceLoop exec textpc%L.rangeCurrentSpace textpc%L.rangeLast
      space_steps more (textstep%L.rangeCurrentSpace) (textstep%L.rangeCurrentSpace_4)
        (textstep%L.rangeCurrentSpace_8) (textstep%L.rangeCurrentSpace_12)
        (textstep%L.rangeCurrentSpace_16) (textstep%L.rangeCurrentSpace_20)


end GWBasic.Proofs.Text.Control.Path
