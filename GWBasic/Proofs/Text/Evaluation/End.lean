import GWBasic.Proofs.Text.Evaluation.Focus
import GWBasic.Proofs.Text.Control.Completion

/-! After a successful side effect, check for trailing input and resume the same BASIC line. -/

namespace GWBasic.Proofs.Text.Evaluation

open Expression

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

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}


def resume (loc : Option Nat) (lines : List Spec.Line) (tail : Code) : Action.Done Unit :=
  fun env st _ => lift env (Spec.advance .terminal st ⟨loc,tail,lines⟩)

def finish (loc : Option Nat) (lines : List Spec.Line) (tail : Code)
    (env : Spec.Environment) (st : Spec.State) (xs : Code) :=
  lift env (if xs=[] then Spec.advance .terminal st ⟨loc,tail,lines⟩
            else Spec.report .terminal st loc .syntaxError)

theorem checkEnd {env : Spec.Environment} (st : Spec.State) :
    perform .terminal st loc env (Spec.Action.expect xs.isEmpty) (resume loc lines raw) =
    finish loc lines raw env st xs := by
  cases xs with
  | nil => rfl
  | cons => rfl

theorem finishStatement (ok : CodeOK r.encoded.body) (tail : Tail r xs) (aligned : Aligned xs) (src : SourceAt w shadow r s loc lines last)
    (active : Active w env shadow loc lines textpc%L.afterStatement s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2000006 ≤ gas) :
    Matches (Related P) (finish loc lines (rest xs) env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) :=
  Control.completeStatement Control.Repair.correction ok tail (fun _ => aligned) src active cur pending enough

theorem skipLimit (tail : List.IsSuffix xs r.encoded.body) : skipCost xs ≤ 6382 := by
  obtain ⟨pre,eq⟩ := tail.trans r.suffix
  have fit := Statement.code_bound r.origin
  rw [Statement.code,←eq,List.flatMap_append,List.length_append] at fit
  have le : leading (packed xs) ≤ (xs.flatMap tokenBytes).length := Interactive.Entry.leading_le _
  unfold skipCost
  omega

theorem skipBound (tail : Tail r xs) : skipCost xs ≤ 6382 := skipLimit tail.suffix

theorem skipNext {x : Token} (tail : Tail r (x :: xs)) : skipCost xs ≤ 6382 :=
  skipLimit ((show List.IsSuffix xs (x::xs) from ⟨[x],rfl⟩).trans tail.suffix)

end GWBasic.Proofs.Text.Evaluation
