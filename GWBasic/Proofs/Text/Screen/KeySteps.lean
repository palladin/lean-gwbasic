import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Screen.Switch
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Control.NextChar

/-! Follow KEY through its two nextChar calls and the mode tests. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Control.Path
open Interactive.Entry (leading leading_le)

verify_text L.keyCommand .. L.keyCommand_20
verify_text L.hideBar .. L.hideBar

def tests : List Interactive.Entry.Test.Case :=
  [⟨.eq,151,textpc%L.hideBar⟩,⟨.ne,152,textpc%L.syntax⟩]

theorem check : Interactive.Entry.Test.Checks exec .X1 textpc%L.keyCommand_20 textpc%L.keyCommand_4 tests := by
  text_chain L.keyCommand_4 to L.keyCommand_20

def go (onBar : Bool) : Int64 := if onBar then textpc%L.keyCommand_20 else textpc%L.hideBar

def via (b : UInt8) : Int64 :=
  if b = modeByte false then go false else if b = modeByte true then go true else textpc%L.syntax

theorem jump : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.keyCommand_20 (CPU.widen b) tests =
    via b := by decide +kernel

theorem readCall (onBar : Bool) (s : CPU.State) :
    Block.atInstruction (go onBar) s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 (switchAt onBar).toUInt64.toBitVec)) := by
  cases onBar
  · exact textstep%L.hideBar s
  · exact textstep%L.keyCommand_20 s

theorem consume {b : UInt8} {need : Nat}
    (a : Active w env shadow loc lines pc s m) (cur : Cursor last (b::packed xs) s)
    (tokens : Tokens xs) (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec)))
    (budget : need + 327682 ≤ gas) (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, need ≤ g ∧ Active w env shadow loc lines dst t u ∧
      Frame s t nextRegs ∧ Cursor last (packed (spaces xs)) t ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have fit := cur.fits
  have le := cur.size
  rw [List.length_cons] at le
  have bound := leading_le (packed xs)
  rw [←tokens.bytes]
  exact callNext a cur bl (by omega) ordinary

theorem redraw {x y} (onBar : Bool) (h : Matches (Related P) x y) :
    Matches (Related P) (keyEffect onBar x) (showKeys onBar y) := by
  cases onBar with
  | false => exact Interactive.Entry.output_match _ h
  | true => exact .request _ fun _ => h

theorem changed (cmd : Command w env) (repair : Correction P)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following (switchAt onBar) s m)
    (cur : Cursor last (packed xs) s) (tail : Tail cmd.row xs) (aligned : Aligned xs)
    (enough : 2000042 ≤ gas) :
    Matches (Related P) (keyEffect onBar (nextKey cmd onBar xs))
      (Console.cycle .terminal gas (.running none m)) := by
  have costLe : cost onBar + 3 + switchCost onBar ≤ 36 := by cases onBar <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+cost onBar+3+switchCost onBar := ⟨gas-(cost onBar+3+switchCost onBar),by omega⟩
  obtain ⟨t,b,fr,active,path⟩ := switch a k
  rw [path]
  apply redraw
  exact Control.completeStatement repair cmd.ok tail (fun _ => aligned) (src.keep fr) active
    (Control.Reference.keep cur fr) cmd.pending (by omega)

end GWBasic.Proofs.Text.Screen
