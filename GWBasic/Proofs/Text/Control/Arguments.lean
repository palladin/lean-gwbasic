import GWBasic.Proofs.Text.Control.Origin
import GWBasic.Proofs.Interactive.Listing.Reference

/-! Drop the command tag, skip blanks, then branch on the first byte
of its arguments. Unpacking text keywords preserves punctuation. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put leading afterSpaces)
open Interactive.Entry.Flow (packed head splitArgs begins)
open Interactive.Entry.Store.Extended (tag)
open Statement (Cursor Changes Drop)
open Record (unpack expandByte)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {s : CPU.State} {stop gas : Nat} {xs : Code} {w shadow : Spec.Workspace}
  {env : Runtime} {m : MachineState} {loc : Option Nat} {lines : List Spec.Line}

theorem Tokens.symbol (a : Tokens xs) (b : UInt8)
    (test : ∀ c : UInt8, tag ((expandByte (Char.ofNat c.toNat)).headD (.char ' ')) = b ↔ c = b
      := by decide +kernel) : head (unpack xs) = b ↔ head xs = b := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    obtain ⟨y,ys,eq,_⟩ := Statement.expanded_head a.ok
    change head (Record.unpackToken t ++ unpack xs) = b ↔ _
    rw [eq,List.cons_append,Interactive.Entry.Flow.head_cons,Interactive.Entry.Flow.head_cons]
    cases t with
    | char c =>
      specialize test c.toNat.toUInt8
      rw [Statement.char_code a.ok] at test
      change expandByte c = y :: ys at eq
      rw [eq] at test
      exact test
    | _ => rw [(List.cons.inj eq).1]

theorem Tokens.begins (a : Tokens xs) (b : UInt8)
    (test : ∀ c : UInt8, tag ((expandByte (Char.ofNat c.toNat)).headD (.char ' ')) = b ↔ c = b
      := by decide +kernel)
    (lo : 32 ≤ b.toNat := by decide) (hi : b.toNat ≤ 126 := by decide)
    (colon : b ≠ 58 := by decide) (quote : b ≠ 39 := by decide) :
    head xs = b ↔ begins (.char (Char.ofNat b.toNat)) (splitArgs (unpack xs)).1 :=
  (a.symbol b test).symm.trans (Interactive.Entry.Flow.split_begins a.ascii lo hi colon quote)

theorem inspect {r : Block.Region} {entry pc endPC : Int64} {cases : List Interactive.Entry.Test.Case}
    {b : UInt8} {branch : UInt8 → Int64}
    (drop : Drop r entry pc)
    (tests : Interactive.Entry.Test.Checks (Block.exec r) .X1 endPC pc cases)
    (target : ∀ x : UInt8, Interactive.Entry.Test.select endPC (CPU.widen x) cases = branch x)
    (cut : ∀ x, r.cut (branch x) = true)
    (cost : cases.length ≤ 100) (h : Active w env shadow loc lines entry s m)
    (a : Tokens xs) (cur : Cursor stop (b :: packed xs) s) (budget : Statement.reserve ≤ gas) :
    ∃ g t u, 131500000 ≤ g ∧ Frame s t Changes ∧ Cursor stop (packed (spaces xs)) t ∧
      Active w env shadow loc lines (branch (head (spaces xs))) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  have limit := cur.fits
  have le := cur.size
  rw [List.length_cons] at le
  have len := Interactive.Entry.leading_le (packed xs)
  unfold Statement.reserve at budget
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+cases.length*2+4+leading (packed xs)*6+1 :=
    ⟨gas-(5+cases.length*2+leading (packed xs)*6),by omega⟩
  obtain ⟨v,fr,next,path⟩ := drop.run cur (k+cases.length*2)
  rw [a.bytes] at next
  obtain ⟨g,t,lo,frame,test⟩ := tests.runSegment v k
  rw [next.head,target] at test
  obtain ⟨u,rep,upper,_,same⟩ := Block.reaches h.here.rep
    (path.trans (test.trans (Block.exit (cut (head (spaces xs))) g t)))
  have keep := fr.trans (frame.weaken (by simp))
  exact ⟨g,t,u,by omega,keep,Reference.keep next frame,h.keep keep (h.toLive.move keep rep upper),upper,same⟩

end GWBasic.Proofs.Text.Control
