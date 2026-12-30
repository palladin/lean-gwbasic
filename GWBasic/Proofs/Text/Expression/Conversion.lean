import GWBasic.Proofs.Text.Expression.ConversionValue

/-! Enter, evaluate and return from all three numeric conversion
keywords in both direct commands and stored program lines. -/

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

namespace Convert
open Spec (NumericType Value Keyword)
open Interactive.Entry.Packed (width)
variable {kind : NumericType} {zs : Code}

theorem evaluated (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed xs ys)
    (h : Top w env shadow r loc lines last dst st n ys
      (if head ys = 40 then textpc%L.conversionCall_12 else textpc%L.syntax) s m)
    (init : Init s) (tag : s.get .X8 = CPU.widen (Group.code (some kind)))
    (depth : 4 * (args xs).length ≤ fuel) (enough : budget st ys + 1 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (match args ys with
       | .char '(' :: ts => parse w fuel 0 ts >>= Group.result (some kind)
       | _ => throw (.basic .syntaxError)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  by_cases openParen : head ys = 40
  case neg =>
    rw [ite_eq_right openParen] at h
    have no : ¬∃ ts, args ys = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr openParen
    split
    · rename_i eq
      exact False.elim (no ⟨_,eq⟩)
    · exact h.active.syntaxError repair pending (by unfold budget at enough;omega)
  rw [ite_eq_left openParen] at h
  obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens openParen
  obtain ⟨_,paren,start⟩ := h.input.punct (by decide)
  obtain ⟨g,rfl⟩ := splitGas gas 1
  obtain ⟨t,u,fr,last,kept,op,eq⟩ := push h tag g
  rw [eq,start]
  exact Group.enter repair (applied repair) sub pending k h init fr last kept op
    (used.trans paren) depth (by omega) cont

theorem correct (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.conversionCall s m)
    (init : Init s) (test : Unary.conversion (head xs) = some kind) (tag : s.get .X8 = width kind)
    (depth : 4 * (args xs).length ≤ fuel) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,rfl⟩ := decoded h.input.toTail.toTokens test
  obtain ⟨_,used,start⟩ := source h.input
  have tokens := h.input.toTail.toTokens.tail
  have pay : budget st (spaces xs) + 1 + 2 + Temps.skipCost xs ≤ gas := by
    have := used.shorter
    have := tokens.length
    unfold budget at enough ⊢
    rw [show size (.keyword (name kind)::xs) = size xs + 1 from rfl] at enough
    unfold Temps.skipCost;omega
  obtain ⟨g,rfl⟩ := splitGas gas (2+Temps.skipCost xs)
  obtain ⟨t,u,top,next,op,eq⟩ := entry h init tag g
  rw [←Nat.add_assoc,eq,start,parseAs w fuel kind tokens]
  exact evaluated repair sub pending k used top next op depth (by omega) cont

end Convert

end GWBasic.Proofs.Text.Expression
