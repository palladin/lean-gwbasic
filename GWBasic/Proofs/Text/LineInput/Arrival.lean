import GWBasic.Proofs.Text.LineInput.Restore

/-! A LINE INPUT answer is related to an arbitrary editor submission. It writes one string, then either advances or reports a trailing syntax error. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)


def context (env : Spec.Environment) (st : Spec.State) (prompt : String) (sym : Symbol) (ix : List Nat)
    (next : Spec.Cursor) (trailing : Bool) (e : Spec.Keyboard.State) : Spec.Session.Context :=
  {env,state := .answer e st ⟨prompt,[],next⟩,lineInput := some (sym,ix,next,trailing)}

inductive Arrival : Invariant where
  | answer {w env shadow loc lines r last xs s m n sym ix row j pos y line u pending prompt : _}
      (h : Active w env shadow loc lines textpc%L.lineWait_4 s m)
      (ch : Checkpoint w shadow r loc lines last xs s)
      (count : Count m.data n) (slot : HasWord m.data 66024 pos)
      (chosen : Expression.Symbols.Selected env sym ix row j pos)
      (array : sym.scalar ix = none) (kind : sym.kind = none)
      (park : Parked s m 2 y) (ok : LineOK line) (sent : Transferred y line u) :
      Arrival (context env (env.state w pending) prompt sym ix ⟨loc,rest xs,lines⟩
        (!(args xs).isEmpty) ⟨.ready,line⟩) none u

def Includes (P : Invariant) := ∀ {s c m}, Arrival s c m → P s c m

theorem submit (chosen : Expression.Symbols.Selected env sym ix row j pos)
    (array : sym.scalar ix = none) (kind : sym.kind = none) :
    Spec.Session.transition .terminal (context env (env.state w pending) prompt sym ix
      ⟨loc,rest xs,lines⟩ (!(args xs).isEmpty) ⟨.ready,line⟩) =
    let next := Assignment.update env row j (.str (text line))
    Evaluation.finish loc lines (rest xs) next (next.reset.state w pending) (args xs) := by
  let done : Action.Done Spec.Workspace := fun e st work =>
    let final := {st with work,column := 0}
    lift e (if !(args xs).isEmpty then Spec.report .terminal final loc .syntaxError
            else Spec.advance .terminal final ⟨loc,rest xs,lines⟩)
  change perform .terminal (env.state w pending) loc env (Spec.Action.store w sym ix (.str (text line))) done = _
  rw [Assignment.storeEq,Action.bind,Symbol.coerce,kind]
  change perform .terminal (env.state w pending) loc env (Assignment.put w sym ix (.str (text line))) done = _
  rw [Assignment.putNamed array chosen]
  unfold done
  cases args xs <;> rfl

theorem correct {ctx c} (a : Arrival ctx c u) :
    Matches (Related P) (Spec.Session.transition .terminal ctx)
      (Console.cycle .terminal Console.statementSlice (.running c u)) := by
  cases a with
  | @answer w env shadow loc lines r last xs s m n sym ix row j pos y line u pending prompt
      h ch count slot chosen array kind park ok sent =>
    have len : line.length ≤ 255 := ok.bound
    have enough : 2001600 ≤ Console.statementSlice := by decide
    obtain ⟨lo,hi⟩ := Assignment.namedRange chosen h.saved.fits
    unfold Heap.floor at lo
    rw [Symbol.size,kind] at hi
    change pos+256 ≤ 61324 at hi
    obtain ⟨g,fuel⟩ := splitGas Console.statementSlice (6*line.length+13)
    obtain ⟨v,a,res,ea⟩ := Answer.lineAnswer h.toLive park ok sent (g+6*line.length+6)
    obtain ⟨ha,saved,cnt,ptr⟩ := reenter h res ch count slot
    obtain ⟨q,b,fr,hb,dst,idx,kb,eb⟩ := target ha ptr (g+6*line.length+3)
    have start : At n textpc%L.lineByte q b :=
      ⟨hb.here.rep,(Expression.Temps.Area.live ha cnt).upper kb⟩
    obtain ⟨k,t,d,left,wr,hd,kd,ed⟩ := copy start (res.bytes.same fr.mem) ok dst idx (by omega) (by omega) g
    obtain ⟨after,checkpoint⟩ := updated hb (saved.same fr.mem) chosen kind ok wr hd kd
    rw [submit chosen array kind,show Console.statementSlice = g+6*line.length+6+7 by omega,ea,eb,ed]
    exact restore after checkpoint pending (by omega)

end GWBasic.Proofs.Text.LineInput
