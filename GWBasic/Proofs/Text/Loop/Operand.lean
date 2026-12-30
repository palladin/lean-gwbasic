import GWBasic.Proofs.Text.Loop.Coerce

/-! The numeric operand check precedes conversion. The destination survives the check and the width lookup. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Control.Stack (Kept origin updateOrigin siteBounds)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow.Stack.Extended (pushSize saveCursor)
open Statement (Rest)
variable {v : Value} {j : Nat} {bs : List UInt8}
open Entry.Flow.Loop (storeRegs narrowBytes)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended (region)
variable {start bound stride : Value}
open Evaluation (Focus)
open Expression (args rest Success budget Consumed Returned)
open Spec (Datum Variable)
open Spec.Session (perform invalidCounter Transition)
variable {raw tail after : Code} {depth need : Nat} {d : Datum}
open Entry.Scan.Extended.Conversion (Site deliveryRegs callRegs)
variable {k : Action.Done Value} {next : Int64}
open Entry.Scan.Extended.Conversion (startSite limitSite stepSite)
open Expression (Caller)
open Expression.Temps (skipCost)


verify_text L.forLoop .. L.forLoop_44
verify_text L.saveStart .. L.saveStart_32
verify_text L.saveLimit .. L.saveLimit_36
verify_text L.forStep .. L.forStep_12
verify_text L.strideValue .. L.strideValue
verify_text L.checkStride .. L.checkStride_20

def operandPC (next : Int64) : Datum → Int64
  | .num _ => next
  | .str _ => textpc%L.typeMismatch

theorem operand (h : Focus w env shadow r loc lines stop n xs pc s m)
    (val : Expression.Returned s m.data d)
    (cmp : Block.atInstruction pc s = .ok (.internal,located (pc+4) (compared s .X15 1)))
    (branch : ∀ a, Block.atInstruction (pc+4) a =
      .ok (.internal,located (if a.equal then textpc%L.typeMismatch else next) a))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (second : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t [] ∧ Focus w env shadow r loc lines stop n xs (operandPC next d) t u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X15 1
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step cmp (gas+1) plain
  obtain ⟨u,last,ku,eu⟩ := hb.step (branch t) gas second
  have eq : (if t.equal then (textpc%L.typeMismatch : Int64) else next) = operandPC next d := by
    cases val with
    | str tag _ => simp [t,compared_eq,tag,operandPC]
    | num held =>
      rw [ite_eq_right]
      · rfl
      simp only [t,compared_eq,held.width_eq]
      cases Spec.Value.kind _ <;> decide
  rw [eq] at last
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,fr,h.move fr last (kb.trans ku),eb.trans eu⟩

theorem widthOf (h : Focus w env shadow r loc lines stop n xs pc s m)
    (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.counterWidth
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X30,.X8] ∧ Focus w env shadow r loc lines stop n xs dst t u ∧
      t.get .X8 = width kind ∧
      Console.cycle .terminal (gas+9) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,path,fr,target⟩ := Scalar.widthCall dest bl plain
  obtain ⟨g,u,low,last,kept,eq⟩ := h.machine.walk path gas
  exact ⟨g,t,u,low,fr,h.move fr last kept,target,eq⟩

end GWBasic.Proofs.Text.Loop
