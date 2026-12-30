import GWBasic.Proofs.Text.Screen.Switch
import GWBasic.Proofs.Text.Statement.Command
import GWBasic.Proofs.Text.Control.Completion

/-! CLS skips whitespace before checking for a mode expression. Without
a mode it clears the text page and resumes at the same delimiter. -/

namespace GWBasic.Proofs.Text.Screen.Cls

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

open Interactive.Entry (SpaceLoop)
open Statement (Drop)

verify_text L.cls .. L.clsArgument_24

def region : Block.Region where
  cut pc := pc == textpc%L.clearText || pc == textpc%L.clsArgument_24

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem drop : Drop region textpc%L.cls textpc%L.clsArgument := by
  constructor
  · intro gas s; exact more (textstep%L.cls s)
  · change SpaceLoop exec textpc%L.clsSpace textpc%L.clsArgument
    space_steps more (textstep%L.clsSpace) (textstep%L.clsSpace_4)
      (textstep%L.clsSpace_8) (textstep%L.clsSpace_12)
      (textstep%L.clsSpace_16) (textstep%L.clsSpace_20)

def tests : List Interactive.Entry.Test.Case :=
  [⟨.eq,0,textpc%L.clearText⟩,⟨.eq,39,textpc%L.clearText⟩,⟨.eq,58,textpc%L.clearText⟩]

theorem check : Interactive.Entry.Test.Checks exec .X1 textpc%L.clsArgument_24 textpc%L.clsArgument tests := by
  text_chain L.clsArgument to L.clsArgument_24

def branch (b : UInt8) : Int64 := if delimiter b then textpc%L.clearText else textpc%L.clsArgument_24

theorem target : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.clsArgument_24 (CPU.widen b) tests =
    branch b := by decide +kernel

theorem cut : ∀ b, region.cut (branch b) = true := by
  intro b; unfold branch; split <;> decide +kernel

def cleared (bar : Bool) (x : Cycle Spec.Session.Context) :=
  if bar then clear x else output "\x1b[2J\x1b[H".toUTF8.data.toList x

theorem eraseMatches {x y} (bar : Bool) (h : Matches (Related P) x y) :
    Matches (Related P) (cleared bar x) (erase bar y) := by
  cases bar with
  | false => exact Interactive.Entry.output_match _ h
  | true => exact .request _ fun _ => h

theorem display (ok : Interactive.Entry.Store.Extended.CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : Aligned xs) (done : delimiter (head xs))
    (src : SourceAt w shadow r s loc lines last)
    (a : Active w env shadow loc lines textpc%L.clearText s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 1400026 ≤ gas) :
    Matches (Related P) (cleared env.keyBar (Spec.Session.lift env
      (Spec.advance .terminal (env.reset.state w pending) ⟨loc,(splitArgs (unpack xs)).2,lines⟩)))
      (Console.cycle .terminal gas (.running none m)) := by
  have costLe : cost env.keyBar ≤ 22 := by cases env.keyBar <;> decide
  obtain ⟨k,rfl⟩ := splitGas gas (cost env.keyBar + 4)
  obtain ⟨v,atPage,first⟩ := step a .refl (textstep%L.clearText s) (k+cost env.keyBar+3)
  obtain ⟨t,u,fr,last,same⟩ := page atPage k
  rw [←Nat.add_assoc,first,same]
  exact eraseMatches _ ((src.keep fr).resume ok (tail.finish aligned done) last
    (Control.Reference.keep cur fr) pending (by omega))

end GWBasic.Proofs.Text.Screen.Cls
