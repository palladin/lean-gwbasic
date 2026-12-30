import GWBasic.Proofs.Text.Expression.Builtin.Enter
import GWBasic.Proofs.Text.Expression.Builtin.Following
import GWBasic.Proofs.Text.Expression.Calls.Punctuation

/-! The opening parenthesis is mandatory. A successful call enters the argument parser with its own zero delimiter. -/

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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}


verify_text L.functionOpen .. L.functionOpen_12

def After (P : Invariant) (f : Fn) : Prop :=
  ∀ {w shadow env r loc lines last target dst st n xs ys s m v gas fuel}
    (c : Context st dst f) (pending : Spec.Pending) (k : Success),
    Parse P fuel →
    Consumed xs ys →
    Top w env shadow r loc lines last target c.stack n ys textpc%L.functionOpen_16 s m →
    ValueAt st.floor n s m.data v → 4 * (args ys).length + 2 ≤ fuel →
    budget st ys + f.reserve + 596 ≤ gas → Next P w shadow r loc lines last dst st xs pending k →
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (afterFirst w fuel f v (args ys)) k) (Console.cycle .terminal gas (.running none m))

theorem openParen (repair : Correction P) (after : After P f)
    (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last dst c.stack n xs textpc%L.functionOpen s m)
    (depth : 4 * (args zs).length ≤ fuel+1) (enough : budget st xs + 2 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (openCall w (fuel+1) f (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,_,_,top,eq⟩ := Calls.check h 40 textpc%L.functionOpen_8
    (textstep%L.functionOpen _) (fun a => textstep%L.functionOpen_4 a) i
  rw [eq]
  by_cases ok : head xs = 40
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr ok
    rw [openCall]
    · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,paren,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  have length := paren.shorter
  have := used.shorter
  obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
  obtain ⟨a,b,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next := textpc%L.functionOpen_12) (textstep%L.functionOpen_8 _) j
  rw [step,start,callAs h.input.toTail.toTokens.tail input,Action.bind]
  apply Calls.argument sub pending _ ready (Calls.room h.room paren)
    (next := textpc%L.functionOpen_16) (textstep%L.functionOpen_12 _)
    (by omega) (by rw [c.credit];have := f.reserve_le;omega)
  intro env' ys n' s' m' v g consumed parsed held bound
  rw [c.credit] at bound
  exact after c pending k sub ((used.trans paren).trans consumed) parsed held
    (by have := consumed.shorter;omega) bound cont

end Builtin

end GWBasic.Proofs.Text.Expression
