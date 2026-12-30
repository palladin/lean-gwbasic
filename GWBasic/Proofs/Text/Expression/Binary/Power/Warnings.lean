import GWBasic.Proofs.Text.Expression.Binary.Power.Conclusion
import GWBasic.Proofs.Interactive.Division.Zero
import GWBasic.Proofs.Text.Expression.Binary.Delivery

/-! Emit the overflow diagnostic and saturate the result using the same routine as addition. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}

verify_text L.powerOverflow_80 .. L.powerOverflow_80

private theorem message : Entry.Scan.Extended.Message textpc%L.powerOverflow textpc%L.powerOverflow_80
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

theorem warning (tag : s.get .X15 = 4) (sign : s.get .X23 = signWord neg)
    (lo : need+40 ≤ gas) : Outcome s (scanRun gas textpc%L.powerOverflow s) need
      (.overflow (.ok (Spec.MBF.largest .single neg))) := by
  obtain ⟨j,rfl⟩ := splitGas gas 40
  obtain ⟨u,fr,out⟩ := message.frame s (j+10)
  obtain ⟨g,t,fuel,run,ft,col,val⟩ := Entry.Scan.Extended.Arithmetic.saturate (p := .single)
    ((fr.reg _ (by decide)).trans tag) ((fr.reg _ (by decide)).trans sign) j
  rw [scanStep (textstep%L.powerOverflow_80 _),run] at out
  exact .warning (g := g) (budget := need) (by omega) ((fr.weaken (by decide)).trans ft) col val out

theorem zero (tag : s.get .X15 = 4)
    (lo : need+4 ≤ gas) : Outcome s (scanRun gas textpc%L.sumZero s) need
      (.ok (.zero .single)) := by
  have path := Entry.Scan.Extended.Arithmetic.zero (p := .single) tag false lo
  change Entry.Scan.Extended.Arithmetic.Done _ _ _ (Value.zero .single,false) at path
  cases path with
  | ok low fr val step => exact .ok low fr val step

end GWBasic.Proofs.Text.Expression.Binary.Power
