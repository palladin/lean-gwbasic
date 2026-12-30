import GWBasic.Proofs.Text.Statement.Standalone
import GWBasic.Proofs.Interactive.Control.Standalone

/-! The four standalone commands test the same three delimiter bytes
at four different positions in the loaded quotation. -/

namespace GWBasic.Proofs.Text.Statement.Exit

open Core AArch64 Interactive
open Interactive.Entry
open Interactive.Entry.Flow (boundaryTests testBoundary)
open Kraken.AArch64 (MachineState)

verify_text L.end .. L.exitSystem
verify_text L.new .. L.newArgument_24
verify_text L.device_close .. L.device_close

def argument : Exit → Int64
  | .finish => textpc%L.endArgument
  | .system => textpc%L.systemArgument
  | .stop => textpc%L.stopArgument
  | .new => textpc%L.newArgument

def fail : Exit → Int64
  | .finish => textpc%L.endArgument_24
  | .system => textpc%L.systemArgument_24
  | .stop => textpc%L.stopArgument_24
  | .new => textpc%L.newArgument_24

def success : Exit → Int64
  | .finish => textpc%L.ok
  | .system => textpc%L.exitSystem
  | .stop => textpc%L.break
  | .new => textpc%L.eraseProgram

def region : Block.Region where
  cut pc := pc == textpc%L.ok || pc == textpc%L.exitSystem || pc == textpc%L.break ||
    pc == textpc%L.eraseProgram || pc == textpc%L.syntax

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem drop (k : Exit) : Drop region k.entry.pc k.argument := by
  cases k with
  | finish =>
    constructor
    · intro gas s; exact more (textstep%L.end s)
    · change SpaceLoop exec textpc%L.endSpace textpc%L.endArgument
      space_steps more (textstep%L.endSpace) (textstep%L.endSpace_4)
        (textstep%L.endSpace_8) (textstep%L.endSpace_12)
        (textstep%L.endSpace_16) (textstep%L.endSpace_20)
  | system =>
    constructor
    · intro gas s; exact more (textstep%L.system s)
    · change SpaceLoop exec textpc%L.systemSpace textpc%L.systemArgument
      space_steps more (textstep%L.systemSpace) (textstep%L.systemSpace_4)
        (textstep%L.systemSpace_8) (textstep%L.systemSpace_12)
        (textstep%L.systemSpace_16) (textstep%L.systemSpace_20)
  | stop =>
    constructor
    · intro gas s; exact more (textstep%L.stop s)
    · change SpaceLoop exec textpc%L.stopSpace textpc%L.stopArgument
      space_steps more (textstep%L.stopSpace) (textstep%L.stopSpace_4)
        (textstep%L.stopSpace_8) (textstep%L.stopSpace_12)
        (textstep%L.stopSpace_16) (textstep%L.stopSpace_20)
  | new =>
    constructor
    · intro gas s; exact more (textstep%L.new s)
    · change SpaceLoop exec textpc%L.newSpace textpc%L.newArgument
      space_steps more (textstep%L.newSpace) (textstep%L.newSpace_4)
        (textstep%L.newSpace_8) (textstep%L.newSpace_12)
        (textstep%L.newSpace_16) (textstep%L.newSpace_20)

theorem tests (k : Exit) : Test.Checks exec .X1 k.fail k.argument (boundaryTests k.success) := by
  cases k with
  | finish => dsimp only [argument]; text_chain L.endArgument to L.endArgument_24
  | system => dsimp only [argument]; text_chain L.systemArgument to L.systemArgument_24
  | stop => dsimp only [argument]; text_chain L.stopArgument to L.stopArgument_24
  | new => dsimp only [argument]; text_chain L.newArgument to L.newArgument_24

theorem invalid (k : Exit) (gas : Nat) (s : CPU.State) :
    exec (gas+1) k.fail s = exec gas textpc%L.syntax s := by
  cases k with
  | finish => exact more (textstep%L.endArgument_24 s)
  | system => exact more (textstep%L.systemArgument_24 s)
  | stop => exact more (textstep%L.stopArgument_24 s)
  | new => exact more (textstep%L.newArgument_24 s)

def destination (k : Exit) (xs : List UInt8) :=
  if delimiter ((afterSpaces xs).headD 0) then k.success else (textpc%L.syntax : Int64)

theorem inspect {s : CPU.State} {b : UInt8} {xs : List UInt8} {stop gas : Nat} {m : MachineState}
    (k : Exit) (h : Cursor stop (b::xs) s)
    (rep : Block.Represents (located k.entry.pc s) m) (budget : reserve ≤ gas) :
    ∃ g t u, 2200000 ≤ g ∧ Frame s t Changes ∧ Block.Represents (located (k.destination xs) t) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have limit := h.fits
  have le := h.size
  rw [List.length_cons] at le
  have pre := leading_le xs
  unfold reserve at budget
  obtain ⟨l,rfl⟩ : ∃ l, gas = l+7+4+leading xs*6+1 :=
    ⟨gas-(12+leading xs*6),by omega⟩
  obtain ⟨a,fr,cur,path⟩ := k.drop.run h (l+7)
  obtain ⟨g,t,lo,frame,branch⟩ := k.tests.runSegment a (l+1)
  rw [cur.head, testBoundary] at branch
  change exec (l+7) k.argument a =
    exec g (if delimiter ((afterSpaces xs).headD 0) then k.success else k.fail) t at branch
  have cut : ∃ g', 2200000 ≤ g' ∧ exec (l+7) k.argument a =
      Block.stop g' (located (k.destination xs) t) := by
    unfold destination
    split
    · rename_i yes
      rw [ite_eq_left yes] at branch
      exact ⟨g,by omega,branch.trans (Block.exit (region := region) (pc := k.success)
        (by cases k <;> decide +kernel) _ _)⟩
    · rename_i no
      obtain ⟨j,rfl⟩ := splitGas g 1
      rw [ite_eq_right no, invalid] at branch
      exact ⟨j,by omega,branch.trans (Block.exit (region := region) (pc := textpc%L.syntax)
        (by decide +kernel) _ _)⟩
  obtain ⟨j,enough,last⟩ := cut
  obtain ⟨u,actual,kept,_,eq⟩ := Block.reaches rep (path.trans last)
  exact ⟨j,t,u,enough,fr.trans (frame.weaken (by simp)),actual,kept,eq⟩

theorem close {s m gas} (rep : Block.Represents (located textpc%L.exitSystem s) m)
    (enough : 2 ≤ gas) :
    Console.cycle .terminal gas (.running none m) = .pure (.done (.ok ())) := by
  obtain ⟨left,rfl⟩ := splitGas gas 2
  obtain ⟨t,call,next,_⟩ := Block.single rep
    (by change (textpc%L.exitSystem : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.exitSystem s)
  obtain ⟨_,ret,_,_⟩ := Block.single next
    (by change (textpc%L.device_close : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.device_close _)
  rw [Block.physical_eq,Block.physical,advance,call]
  dsimp only
  rw [advance,ret]

end GWBasic.Proofs.Text.Statement.Exit
