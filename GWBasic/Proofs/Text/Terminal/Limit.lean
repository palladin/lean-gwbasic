import GWBasic.Proofs.Text.Terminal.Optional

/-! Zero and unsigned upper-bound checks branch to the interpreter's illegal-function-call handler. -/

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
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)
variable {col row vis : Option Nat}


variable {next : Int64} {x : Word}

theorem Ending.maximum (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 256) (value : s.get reg = .ofNat 64 i) (bound : j ≤ 256)
    (cmp : Block.atInstruction pc s = .ok (.internal,located next (compared s reg x)))
    (limit : x = .ofNat 64 j)
    (branch : ∀ t, Block.atInstruction next t =
      .ok (.internal,located (if t.ge && !t.equal then textpc%L.illegal else dst) t)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (plain' : next ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if j < i then textpc%L.illegal else dst)
      (compared s reg x) b ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨a,ha,sa⟩ := h.step (rs:=[]) Frame.refl.cmp cmp (gas+1) plain
  obtain ⟨b,hb,sb⟩ := ha.step (rs:=[]) .refl (branch _) gas plain'
  subst x
  simp only [higher small bound value] at hb
  exact ⟨b,hb,sa.trans sb⟩

theorem Ending.nonzero (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 256) (value : s.get reg = .ofNat 64 i)
    (branch : Block.atInstruction pc s =
      .ok (.internal,located (if s.get reg == 0 then textpc%L.illegal else dst) s)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if i = 0 then textpc%L.illegal else dst) s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,hb,run⟩ := h.step (rs:=[]) .refl branch gas plain
  simp only [zero small value] at hb
  exact ⟨_,hb,run⟩

end GWBasic.Proofs.Text.Terminal
