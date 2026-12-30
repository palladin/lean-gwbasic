import GWBasic.Proofs.Text.Expression.Builtin.Open
import GWBasic.Proofs.Text.Expression.Select

/-! Check the dollar suffix for CHR$, STRING$, MID$ and STR$ before evaluating any argument. -/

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


verify_text L.stringSuffix .. L.stringSuffix_8

theorem suffix (repair : Correction P) (after : After P f) (sub : Parse P fuel)
    (pending : Spec.Pending) (k : Success) (used : Consumed zs xs)
    (h : Top w env shadow r loc lines last dst c.stack n xs (entry f) s m)
    (depth : 4 * (args zs).length ≤ fuel+1) (enough : budget st xs + 4 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (start w (fuel+1) f (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  cases test : f.dollar with
  | false =>
    rw [entry,test] at h
    unfold start
    rw [test]
    exact openParen repair after sub pending k used h depth (by omega) cont
  | true =>
    rw [entry,ite_eq_left test] at h
    obtain ⟨i,rfl⟩ := splitGas gas 2
    obtain ⟨t,u,_,_,top,eq⟩ := Calls.check h 36 textpc%L.stringSuffix_8
      (textstep%L.stringSuffix _) (fun a => textstep%L.stringSuffix_4 a) i
    unfold start
    rw [eq,test,ite_eq_left rfl]
    by_cases ok : head xs = 36
    case neg =>
      rw [ite_eq_right ok] at top
      have no : ¬∃ ts, args xs = .char '$' :: ts := mt (h.input.toTail.toTokens.begins 36).mpr ok
      split
      · rename_i e;exact False.elim (no ⟨_,e⟩)
      · exact top.active.syntaxError repair pending (by unfold budget at enough;omega)
    rw [ite_eq_left ok] at top
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char '$' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
    obtain ⟨_,dollar,first⟩ := h.input.punct (by decide)
    have pay := Calls.price st h.input dollar
    obtain ⟨j,rfl⟩ := splitGas i (skipCost ts)
    obtain ⟨a,b,_,_,ready,step⟩ := Calls.advance top (by decide)
      (next := textpc%L.functionOpen) (textstep%L.stringSuffix_8 _) j
    rw [step,first]
    change Matches _ (perform _ _ _ _ (openCall _ _ _ (spaces (args ts))) _) _
    rw [←trimmed h.input.toTail.toTokens.tail]
    exact openParen repair after sub pending k (used.trans dollar) ready depth (by omega) cont

theorem call (repair : Correction P) (after : After P f) (sub : ∀ i ≤ fuel, Parse P i)
    (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (f.token :: xs) textpc%L.callFunction s m)
    (depth : 4 * (args (f.token :: xs)).length ≤ fuel) (enough : budget st (f.token :: xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (f.token :: xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args (f.token :: xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨_,used⟩ := token h.input
  have := used.shorter
  cases fuel with
  | zero => omega
  | succ fuel =>
    have pay : budget st (spaces xs) + 4 + 8 + skipCost xs + 5 ≤ gas := by
      have := h.input.toTail.toTokens.tail.length
      unfold budget at enough ⊢
      rw [show size (f.token::xs) = size xs + 1 from rfl] at enough
      unfold skipCost;omega
    obtain ⟨i,rfl⟩ := splitGas gas (8+skipCost xs+5)
    obtain ⟨c,g,t,u,le,top,eq⟩ := enter h i
    rw [←Nat.add_assoc,←Nat.add_assoc,eq,source h.input]
    exact suffix repair after (sub _ (by omega)) pending k used top depth (by omega) cont

end Builtin

end GWBasic.Proofs.Text.Expression
