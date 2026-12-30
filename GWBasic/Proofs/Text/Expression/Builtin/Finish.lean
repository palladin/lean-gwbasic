import GWBasic.Proofs.Text.Expression.Builtin.Return

/-! Finish a successful function body, or report a missing parenthesis with every earlier effect preserved. -/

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


open Spec.Expression (closing)

def close (v : Datum) (xs : Code) : Spec.Action (Datum × Code) := do
  return (v, ← closing xs)

theorem finish (repair : Correction P) (pending : Spec.Pending) (k : Success) (used : Consumed zs xs)
    (h : Waiting w env shadow r loc lines last c n xs textpc%L.functionDone s m)
    (val : ValueAt st.floor n s m.data v) (enough : budget st xs ≤ gas + 300000)
    (cont : Next P w shadow r loc lines last dst st zs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (close v (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have minGas : 2028135 ≤ gas := by unfold budget at enough;omega
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨t,u,top,value,eq⟩ := checkEnd h val i
  rw [eq]
  by_cases ok : head xs = 41
  case neg =>
    rw [ite_eq_right ok] at top
    have no : ¬∃ ts, args xs = .char ')' :: ts := mt (h.input.toTail.toTokens.begins 41).mpr ok
    rw [close,closing]
    · exact top.active.syntaxError repair pending (by omega)
    · exact fun ts e => no ⟨ts,e⟩
  rw [ite_eq_left ok] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ')' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨_,paren,first⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  obtain ⟨j,rfl⟩ := splitGas i (4+skipCost ts)
  obtain ⟨a,b,ready,held,step⟩ := resume top value j
  rw [←Nat.add_assoc,step,first,close,closing,←trimmed h.input.toTail.toTokens.tail]
  exact cont (used.trans paren) ready held (by omega)

end Builtin

end GWBasic.Proofs.Text.Expression
