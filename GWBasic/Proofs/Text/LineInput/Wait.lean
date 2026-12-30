import GWBasic.Proofs.Text.LineInput.Output

/-! Save the destination separately from the cursor. The editing invariant covers any future legal line and every transferred machine state. -/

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
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)


def request (loc : Option Nat) (lines : List Spec.Line) (prompt : String) : Assignment.Destination :=
  fun tail sym ix xs env st =>
    if sym.kind.isNone then
      output (encoded prompt) (.pure (.next (context env st prompt sym ix ⟨loc,tail,lines⟩ (!xs.isEmpty) ⟨.editing,[]⟩)))
    else lift env (Spec.report .terminal st loc .typeMismatch)

theorem wait (inc : Includes P) (h : Active w env shadow loc lines textpc%L.lineTarget_28 s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (count : Count m.data n) (slot : HasWord m.data 66024 pos)
    (chosen : Expression.Symbols.Selected env sym ix row j pos) (array : sym.scalar ix = none)
    (kind : sym.kind = none) (msg : Prompt r last (s.get .X2) prompt) (enough : 9000 ≤ gas) :
    Matches (Related P) (request loc lines prompt (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,left,fr,hu,ku,eu⟩ := outputPrompt h ch count msg enough
  obtain ⟨k,rfl⟩ := splitGas g 5
  obtain ⟨q,a,fq,ha,ka,y,park,ea⟩ := Answer.lineWait hu k
  rw [request,kind,ite_eq_left (by rfl),eu,ea]
  apply output_match
  have cnt : Count a.data n := ((ku.trans ka).memory _ _ (by decide) (by decide)).trans count
  have dst : HasWord a.data 66024 pos := ((ku.trans ka).memory _ _ (by decide) (by decide)).trans slot
  let next : Spec.Cursor := ⟨loc,rest xs,lines⟩
  let initial := context env (env.state w pending) prompt sym ix next (!(args xs).isEmpty) ⟨.editing,[]⟩
  exact .next (.editing (w:=.answer (env.state w pending) ⟨prompt,[],next⟩) (ctx:=initial)
    LineOK.empty Reader.empty_editor (park.nonzero (by decide))
    (fun _ _ ok sent => inc (.answer (pending:=pending) (prompt:=prompt) ha (ch.same (fq.mem.trans fr.mem))
      cnt dst chosen array kind park ok sent)))

theorem beginWait (inc : Includes P) (h : Active w env shadow loc lines textpc%L.lineTarget_16 s m)
    (ok : CodeOK r.encoded.body) (input : Input r xs) (src : SourceAt w shadow r s loc lines last)
    (cur : Cursor last (packed xs) s) (count : Count m.data n) (dst : s.get .X19 = .ofNat 64 pos)
    (chosen : Expression.Symbols.Selected env sym ix row j pos) (array : sym.scalar ix = none)
    (kind : sym.kind = none) (msg : Prompt r last (s.get .X2) prompt) (enough : 9030 ≤ gas) :
    Matches (Related P) (request loc lines prompt (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 30
  obtain ⟨start,eq⟩ := Terminal.saveWord h .X19 488 dst (k+29)
  obtain ⟨g,t,u,left,hu,two,ch,high,run⟩ := save start ok input src cur k
  have cnt : Count u.data n := (high.memory _ _ (by decide) (by decide)).trans
    ((High.other (p:=66024) m.data (.ofNat 64 pos) 8 (by decide) (by decide) (by decide)).trans count)
  have slot : HasWord u.data 66024 pos := (high.memory _ _ (by decide) (by decide)).trans (High.read ..)
  rw [eq,run]
  rw [←two] at msg
  exact wait inc hu ch cnt slot chosen array kind msg (by omega)

end GWBasic.Proofs.Text.LineInput
