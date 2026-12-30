import GWBasic.Proofs.Text.Control.Tail

/-! The assembly returns through afterStatement. Unexpected bytes
report syntax errors here, after the effects of the command. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame Context located)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (Shape packed head splitArgs)
open Statement (Fragment normalized handler Cursor Rest delimiter)
open Record (unpack)
open Spec (Code Token spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas last : Nat}
  {r : Fragment} {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Path

open Statement.After hiding more exec in
theorem endTests : Interactive.Entry.Test.Checks Path.exec .X1
    textpc%L.skipSeparator textpc%L.afterStatement Statement.After.check := by
  text_chain L.afterStatement to L.skipSeparator

theorem badEnd : ∀ b : UInt8, ¬delimiter b →
    Interactive.Entry.Test.select textpc%L.skipSeparator (CPU.widen b) Statement.After.check =
      textpc%L.syntax := by decide +kernel

theorem completeStatement (repair : Correction P) (ok : CodeOK r.encoded.body)
    (tail : Tail r xs) (aligned : delimiter (head xs) → Screen.Aligned xs)
    (src : SourceAt w shadow r s loc lines last)
    (active : Active w env shadow loc lines textpc%L.afterStatement s m)
    (cur : Cursor last (packed xs) s) (pending : Spec.Pending) (enough : 2000006 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (if (splitArgs (unpack xs)).1 = [] then
        Spec.advance .terminal (env.state w pending) ⟨loc,(splitArgs (unpack xs)).2,lines⟩
       else Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  simp only [Path.empty tail.toTokens]
  split
  · rename_i done
    exact src.resume ok (tail.finish (aligned done) done) active cur pending (by omega)
  · rename_i bad
    obtain ⟨k,t,u,le,_,_,ready,same⟩ := Path.test endTests active cur (need := 2000000) (gas := gas) enough
    rw [badEnd _ bad] at ready
    rw [same]
    exact ready.syntaxError repair pending le

end GWBasic.Proofs.Text.Control
