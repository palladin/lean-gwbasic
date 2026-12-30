import GWBasic.Proofs.Text.Expression.Radix.Advance

/-! At the lexical boundary the assembly either already left on a blank
or rejects the first non-digit. Both exits preserve the next operand. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Core AArch64
open Interactive.Entry (Frame located get_put splitGas afterSpaces leading inspect read_put)
open Interactive.Entry.Packed (Holds)
open Interactive.Entry.Flow.Expression.Radix (Acc Decoded)
open Interactive.Entry.Scan.Extended (exec more region)
open Interactive.Entry.Scan.Extended.Flow.Expression.Radix (choose accumulate word positive)
open Kraken.AArch64 (MachineState XReg)
open Statement (Changes)
open Control.Path (nextRegs)
open Control.Reference (keep)

open Interactive.Entry.Scan.Extended.Flow.Expression.Radix.Base (test acc finishPC morePC)

variable {s t : CPU.State} {b : UInt8} {gas last need : Nat} {pc dst : Int64}

abbrev regs : List XReg := [.X0,.X1,.X4,.X8,.X17,.X20,.X22,.X23,.X27,.X30]

def endpoint (base : Base) (v : Nat) : Int64 :=
  if v < base.limit then textpc%L.atomEnd else textpc%L.overflow

def Outcome (last need : Nat) (base : Base) (v : Nat) (xs : Code) (s : CPU.State)
    (trace : Block.Trace) : Prop :=
  ∃ g t, need ≤ g ∧ trace = exec g (endpoint base v) t ∧ Frame s t regs ∧
    (v < base.limit → Cursor last (packed (spaces xs)) t ∧ Holds t (.integer v.toInt16))

theorem Outcome.pre {v : Nat} {trace : Block.Trace} (fr : Frame s t regs)
    (h : Outcome last need base v xs t trace) : Outcome last need base v xs s trace := by
  obtain ⟨g,u,le,eq,f,k⟩ := h
  exact ⟨g,u,le,eq,fr.trans f,k⟩

private theorem terminal (span : Span base [] xs) (valid : Tokens xs)
    (cur : Cursor last (packed (spaces xs)) s) (a : Acc base n s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+16) (resumePC base xs) s = exec g (finishPC base) t ∧
      Frame s t [.X22] := by
  rw [resumePC]
  split
  · rename_i h
    have same : finishPC base = textpc%L.basedEnd := by
      cases base <;> first | exact False.elim (h.1 rfl) | rfl
    rw [same]
    exact ⟨_,_,by omega,rfl,.refl⟩
  · rename_i h
    have trim : final base xs = spaces xs := by
      unfold final
      split
      · rfl
      rename_i ne
      cases xs with
      | nil => rfl
      | cons t xs =>
        have plain : t ≠ .char ' ' := by intro e;subst t;exact h ⟨ne,rfl⟩
        simp [spaces,plain]
    have stop := span.stop valid
    rw [trim] at stop
    obtain ⟨g,t,le,path,fr,_⟩ := choose (ch := head (spaces xs)) cur.head a.ready gas
    simp only [stop,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at path
    exact ⟨g,t,le,path,fr⟩

theorem finish (span : Span base [] xs) (valid : Tokens xs)
    (cur : Cursor last (packed (spaces xs)) s) (a : Acc base n s) (fit : n < base.limit)
    (lo : need+25 ≤ gas) :
    Outcome last need base n xs s (exec gas (resumePC base xs) s) := by
  obtain ⟨g,rfl⟩ := splitGas gas 16
  obtain ⟨j,t,le,path,fr⟩ := terminal span valid cur a g
  obtain ⟨k,rfl⟩ := splitGas j 9
  obtain ⟨l,u,ge,word,fu,held⟩ := signed (a.keep fr) fit k
  unfold Outcome endpoint
  rw [ite_eq_left fit]
  exact ⟨l,u,by omega,path.trans word,(fr.weaken (by decide)).trans (fu.weaken (by decide)),
    fun _ => ⟨keep (keep cur fr) fu,held⟩⟩

end GWBasic.Proofs.Text.Expression.Radix
