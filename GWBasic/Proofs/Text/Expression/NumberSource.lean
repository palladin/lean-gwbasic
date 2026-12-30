import GWBasic.Proofs.Text.Expression.Length

/-! A packed numeric token ends its scanner chunk. Reading that
token leaves the next word aligned in both representations. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)

variable {v : Value}


open Spec.Tokenizer

private def Alone (ts : Code) := ∀ v rest, ts = .numeric v :: rest → rest = []

private theorem chars (cs : List Char) (f : Char → Char := id) :
    Alone (cs.map fun c => Token.char (f c)) := by
  cases cs <;> exact fun _ _ => nofun

private theorem numeric (target : Bool) (cs : List Char) : Alone (decimal target cs).1 := by
  dsimp only [decimal,Id.run,pure,Pure.pure]
  generalize digits cs = z
  obtain ⟨ds,ys⟩ := z
  dsimp only
  split
  · exact chars _
  split <;> exact fun _ _ h => (List.cons.inj h).2.symm

private theorem spelling (c : Char) (cs : List Char) : Alone (word c cs).1 := by
  dsimp only [word]
  generalize Spec.Keyword.read _ = kw
  cases kw with
  | some k =>
    cases k <;> exact fun _ _ => nofun
  | none =>
    dsimp only
    split
    · exact fun _ _ => nofun
    · exact chars _

private theorem single (target : Bool) (c : Char) (cs : List Char) :
    Alone (Record.unit c (chunk target c cs).1) := by
  unfold Record.unit
  split
  · dsimp only [chunk]
    split
    · exact numeric _ _
    dsimp only
    unfold Spec.Tokenizer.read
    split
    · exact chars _
    · exact chars _
    · exact fun _ _ => nofun
    · have kind : ∀ v, (radix cs).1 ≠ .numeric v := by
        intro v
        cases cs with
        | nil => exact nofun
        | cons a cs =>
          dsimp only [radix]
          split
          · exact nofun
          split <;> exact nofun
      exact fun _ _ h => False.elim (kind _ (List.cons.inj h).1)
    · split
      · exact spelling _ _
      · exact fun _ _ => nofun
  · exact fun _ _ => nofun

theorem aligned (h : Aligned (.numeric v :: xs)) : Aligned xs := by
  obtain ⟨k,target,cs,ok,start⟩ := h
  induction k generalizing target cs with
  | zero => contradiction
  | succ k ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have valid := (Interactive.Entry.Store.chunk_ok ok target).2
      have alone := single target c cs
      rw [Record.pack] at start
      dsimp only at start
      cases eq : Record.unit c (chunk target c cs).1 with
      | nil =>
        rw [eq,List.nil_append] at start
        exact ih _ _ valid start
      | cons t ts =>
        rw [eq,List.cons_append] at start
        obtain ⟨rfl,same⟩ := List.cons.inj start
        rw [alone _ _ eq,List.nil_append] at same
        exact ⟨_,_,_,valid,same⟩

theorem source (h : Input r (.numeric v :: xs)) :
    Input r (spaces xs) ∧ Consumed (.numeric v :: xs) (spaces xs) ∧
      args (.numeric v :: xs) = .numeric v :: args xs := by
  have shape : Shape .code (.numeric v :: unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop shape.step
  have valid := tail.toTokens
  have start : args (.numeric v :: xs) = .numeric v :: args xs := rfl
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  refine ⟨⟨tail.spaced,(aligned h.aligned).spaces,space_free _⟩,⟨?_,?_,sameRest valid,(Taken.one start).spaced⟩,start⟩
  · rw [start,List.length_cons,trimmed valid];omega
  · rw [Interactive.Entry.Flow.size_cons]
    have := valid.length
    have nonempty : 0 < (tokenBytes (.numeric v)).length := by cases v <;> exact Nat.zero_lt_succ _
    omega

end Number


end GWBasic.Proofs.Text.Expression
