import GWBasic.Proofs.Text.Control.Arguments
import GWBasic.Proofs.Text.Silent

/-! Exact-length symbolic paths. An instruction sequence ends at
gas zero in the local proof. The actual console retains every unused
instruction in the caller's budget. -/

namespace GWBasic.Proofs.Text.Control.Path

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas SpaceLoop leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

def region : Block.Region where
  cut _ := false

noncomputable abbrev exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

theorem reach {cost : Nat} {rs : List XReg}
    (h : Active w env shadow loc lines pc s m) (fr : Frame s t rs)
    (path : exec cost pc s = exec 0 dst t) (left : Nat)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    ∃ b, Active w env shadow loc lines dst t b ∧
      Console.cycle .terminal (left+cost) (.running none m) = Console.cycle .terminal left (.running none b) := by
  obtain ⟨b,rep,kept,same⟩ := Block.silent h.here.rep path left
  exact ⟨b,h.keep fr (h.toLive.move fr rep kept curr last) mode number base column,same⟩

open Interactive.Entry.Test (Checks)

theorem exactSteps {cs} (checks : Checks exec .X1 dst pc cs) (s : CPU.State) :
    ∃ k t, k ≤ cs.length*2 ∧ Frame s t [] ∧
      exec k pc s = exec 0 (Interactive.Entry.Test.select dst (s.get .X1) cs) t := by
  induction checks generalizing s with
  | nil => exact ⟨0,s,by decide,Frame.refl,rfl⟩
  | @cons c cs pc next pair tail ih =>
    rw [List.length_cons,Nat.succ_mul,Interactive.Entry.Test.select]
    split
    · rename_i yes
      exact ⟨2,_,by omega,Frame.refl.cmp,by rw [pair 0 s,ite_eq_left yes]⟩
    · rename_i no
      obtain ⟨k,t,le,fr,path⟩ := ih (Interactive.Entry.compared s .X1 c.rhs)
      exact ⟨k+2,t,by omega,Frame.refl.cmp.trans fr,by rw [pair,ite_eq_right no];exact path⟩

theorem test {cs} (checks : Checks exec .X1 dst pc cs)
    (h : Active w env shadow loc lines pc s m) (cur : Cursor stop (packed xs) s)
    (budget : need + cs.length*2 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t [] ∧ Cursor stop (packed xs) t ∧
      Active w env shadow loc lines (Interactive.Entry.Test.select dst (CPU.widen (head xs)) cs) t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨k,t,le,fr,path⟩ := exactSteps checks s
  rw [cur.head] at path
  obtain ⟨g,rfl⟩ := splitGas gas k
  obtain ⟨u,last,same⟩ := reach h fr path g
  exact ⟨g,t,u,by omega,fr,cur.keep fr,last,same⟩

theorem spaced {b : UInt8} (drop : Drop region pc dst) (a : Tokens xs)
    (h : Active w env shadow loc lines pc s m) (cur : Cursor stop (b :: packed xs) s)
    (budget : need + 393221 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t Changes ∧ Cursor stop (packed (spaces xs)) t ∧
      Active w env shadow loc lines dst t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have limit := cur.fits
  have room := cur.size
  rw [List.length_cons] at room
  have le := Interactive.Entry.leading_le (packed xs)
  obtain ⟨v,fr,next,path⟩ := drop.run cur 0
  rw [a.bytes] at next
  obtain ⟨g,rfl⟩ := splitGas gas (0+4+leading (packed xs)*6+1)
  obtain ⟨u,last,same⟩ := reach h fr path g
  exact ⟨g,v,u,by omega,fr,next,last,same⟩

theorem empty (a : Tokens xs) :
    (splitArgs (unpack xs)).1 = [] ↔ delimiter (head xs) := by
  cases xs with
  | nil => exact iff_of_true rfl (.inl rfl)
  | cons t xs =>
    obtain ⟨x,as,h,_,_,colon,quote⟩ := Statement.expanded_head a.ok
    change (splitArgs (Record.unpackToken t ++ unpack xs)).1 = [] ↔ _
    unfold head
    rw [Statement.first_token,Statement.delimiter_tag a.ok,h,List.cons_append,← quote,← colon]
    rw [splitArgs,Spec.Parser.splitStatement.split]
    by_cases c : x = .char ':'
    · subst x; simp
    by_cases q : x = .char '\''
    · subst x; simp
    simp [q,c]


end GWBasic.Proofs.Text.Control.Path
