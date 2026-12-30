import GWBasic.Proofs.Text.Screen.KeySteps
import GWBasic.Proofs.Text.Control.Invalid

/-! Synchronize KEY ON, KEY OFF and invalid arguments for both direct
and stored statements, including the case that opens the line editor. -/

namespace GWBasic.Proofs.Text.Screen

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

theorem valid (cmd : Command w env) (repair : Correction P)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following (go onBar) s m)
    (cur : Cursor last (packed xs) s) (tail : Tail cmd.row xs)
    (align : Aligned xs) (trim : spaces (splitArgs (unpack xs)).1 = (splitArgs (unpack xs)).1)
    (hd : head xs = modeByte onBar) (enough : 2400000 ≤ gas) :
    Matches (Related P) (keyAction cmd xs) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ys,rfl⟩ := modeStart tail.toTokens hd
  rw [enabled cmd align trim tail.toTokens.tail]
  have first : packed (mark (modeByte onBar) :: ys) = modeByte onBar :: packed ys := by cases onBar <;> rfl
  rw [first] at cur
  obtain ⟨g,t,u,ge,active,fr,after,path⟩ := consume a cur tail.toTokens.tail (readCall onBar s)
    (need := 2000042) (gas := gas) (by omega) (by cases onBar <;> decide +kernel)
  rw [path]
  obtain ⟨k,target,cs,text,eq⟩ := align
  have next : Aligned ys := following (k:=k) (target:=target) text [] eq.symm (by cases onBar <;> decide)
  exact changed cmd repair (src.keep fr) active after (modeTail tail) next.spaces ge

theorem key (cmd : Command w env) (repair : Correction P)
    (start : handler (body cmd.row) = .key)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.keyCommand s m)
    (cur : Cursor last (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := keyStart cmd.ok start
  rw [keySpec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  change Cursor last (150 :: packed xs) s at cur
  obtain ⟨g,t,u,ge,read,fr,atMode,path⟩ := consume (dst := textpc%L.keyCommand_4)
    a cur tokens (textstep%L.keyCommand s) (need := 2400004) (gas := gas)
    (Nat.le_trans (by decide : _ ≤ Statement.reserve) enough)
  obtain ⟨k,v,b,le,keep,cursor,here,same⟩ := Control.Path.test check read atMode
    (need := 2400000) (gas := g) ge
  rw [jump,via] at here
  rw [path,same]
  have line := (src.keep fr).keep keep
  have tail := keyTail cmd.ok first
  have trim := trimAgain tokens
  by_cases off : head (spaces xs) = modeByte false
  · rw [ite_eq_left off] at here
    exact valid cmd repair line here cursor tail aligned.spaces trim off le
  rw [ite_eq_right off] at here
  by_cases on' : head (spaces xs) = modeByte true
  · rw [ite_eq_left on'] at here
    exact valid cmd repair line here cursor tail aligned.spaces trim on' le
  rw [ite_eq_right on'] at here
  rw [invalid cmd trim (mt (mode_iff tokens.rest aligned.spaces false).mp off)
    (mt (mode_iff tokens.rest aligned.spaces true).mp on')]
  exact here.syntaxError repair cmd.pending (by omega)

theorem direct (repair : Correction P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .key) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact key cmd.command repair eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.enough

theorem stored (repair : Correction P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .key) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact key cmd.command repair eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.enough

end GWBasic.Proofs.Text.Screen
