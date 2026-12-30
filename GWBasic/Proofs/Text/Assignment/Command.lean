import GWBasic.Proofs.Text.Assignment.Start
import GWBasic.Proofs.Text.Assignment.Implicit
import GWBasic.Proofs.Text.Control.Invalid

/-! A single assignment routine covers both spellings in direct and stored execution. -/

namespace GWBasic.Proofs.Text.Assignment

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

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}

theorem implicitSpec (cmd : Command w env) (start : handler (body cmd.row) = .assignment) :
    cmd.spec = run w env cmd.pending cmd.loc cmd.following (normalized cmd.row) := by
  obtain ⟨_,c,xs,first,unknown,split⟩ := implicitInput cmd start
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [Statement.semantic cmd.ok,split,run,first]
  generalize name : Spec.identifier (.char c :: xs) = result at unknown ⊢
  obtain ⟨word,tail⟩ := result
  change word ∉ Statement.commandNames at unknown
  simp only
  split
  all_goals try exact False.elim (unknown (by decide))
  rfl

theorem correct (cmd : Command w env)
    (start : handler (body cmd.row) = .assignment)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.assign s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  have input := (implicitInput cmd start).1
  rw [implicitSpec cmd start]
  rw [Statement.physical cmd.ok] at cur
  have h : Focus w env shadow cmd.row cmd.loc cmd.following last 0 (normalized cmd.row) textpc%L.assign s m :=
    ⟨cmd.ok,input,src,a,cur,scratch,by simpa using input.length⟩
  exact assign h (by unfold Statement.reserve at enough;have := Evaluation.bound input;omega)

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .assignment) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact correct cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem storedImplicit (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .assignment) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact correct cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

theorem directLet (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .letVar) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact explicit cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem storedLet (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .letVar) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact explicit cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text.Assignment
