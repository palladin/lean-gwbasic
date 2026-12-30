import GWBasic.Proofs.Text.Terminal.Field
import GWBasic.Proofs.Text.Expression.Path

/-! Read the three arguments and dispatch on the saved command byte. -/

namespace GWBasic.Proofs.Text.Terminal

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
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)


private def commands : List Case :=
  [⟨.eq,154,textpc%L.colorCommand⟩,⟨.eq,156,textpc%L.locateCommand⟩,⟨.eq,155,textpc%L.widthCommand⟩]

private theorem checks : Checks exec .X2 textpc%L.screenReady_40 textpc%L.screenReady_16 commands := by
  text_chain L.screenReady_16 to L.screenReady_40

theorem ready (h : Active w env shadow loc lines textpc%L.screenReady s m)
    (buf : Slots m.data key vs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Active w env shadow loc lines (target key) t u ∧
      Loaded t vs ∧ Frame s t [.X2,.X3,.X5,.X7] ∧
      Console.cycle .terminal (gas+10) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,ka,sa⟩ := loadWord h .X2 456 buf.command (gas+9)
  obtain ⟨b,hb,kb,sb⟩ := fetch ha (buf.keep (.upper ka)) .X3 0 (gas+8)
  obtain ⟨c,hc,kc,sc⟩ := fetch hb kb .X5 1 (gas+7)
  obtain ⟨d,hd,_,sd⟩ := fetch hc kc .X7 2 (gas+6)
  let v := (((s.put .X2 (.ofNat 64 key.tag)).put .X3 (.ofNat 64 (code (field vs 0)))).put
    .X5 (.ofNat 64 (code (field vs 1)))).put .X7 (.ofNat 64 (code (field vs 2)))
  have fr : Frame s v [.X2,.X3,.X5,.X7] := by unfold v; keep_registers
  obtain ⟨t,ft,k,le,path⟩ := Expression.Path.test checks v
  have select : Interactive.Entry.Test.select textpc%L.screenReady_40 (v.get .X2) commands = target key := by
    simp only [v,get_put,reduceCtorEq,↓reduceIte]
    cases key <;> rfl
  rw [select] at path
  change k ≤ 6 at le
  have step := path 0
  rw [Nat.zero_add] at step
  obtain ⟨u,last,run⟩ := reach hd ft step (gas+6-k)
  rw [Nat.sub_add_cancel (by omega)] at run
  refine ⟨gas+6-k,t,u,by omega,last,⟨buf.small,?_,?_,?_⟩,fr.trans (ft.weaken (by simp)),?_⟩
  · rw [ft.reg _ (by decide)];simp [v,get_put]
  · rw [ft.reg _ (by decide)];simp [v,get_put]
  · rw [ft.reg _ (by decide)];simp [v,get_put]
  · exact sa.trans (sb.trans (sc.trans (sd.trans run)))

end GWBasic.Proofs.Text.Terminal
