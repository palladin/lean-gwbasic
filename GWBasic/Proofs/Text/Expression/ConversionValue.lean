import GWBasic.Proofs.Text.Expression.Warning
import GWBasic.Proofs.Text.Expression.ConversionEntry
import GWBasic.Proofs.Interactive.Conversion.Warnings

/-! Numeric conversions can succeed, fail, or warn and resume with
a saturated single. Preserve the output that precedes the resumption. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Convert
open Spec (NumericType Value Keyword)
open Interactive.Entry.Packed (width)
variable {kind : NumericType} {zs : Code}

open Interactive.Entry.Scan.Extended (region exec)
open Interactive.Entry.Scan.Extended.Conversion (Delivery callRegs deliveryRegs atomSite)
open Spec (Evaluation)

def result (e : Evaluation Value) (xs : Code) : Spec.Action (Datum × Code) := do
  return (.num (← Spec.Action.liftEval e), xs)

theorem warns (x : Value) (xs : Code) (k : Success) :
    perform .terminal (env.state w pending) loc env (result (.overflow (.ok x)) xs) k =
      output "Overflow\r\n".toUTF8.data.toList (k env (env.reset.state w pending) (.num x,xs)) := by
  rw [result,Spec.Action.liftEval,Action.bind,Action.bind,Action.write]
  rfl

theorem delivery {e : Evaluation Value}
    (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (used : Consumed xs ys)
    (h : Top w env shadow r loc lines last dst st n ys textpc%L.numericPop_28 s m)
    (out : Delivery s t textpc%L.atomEnd need (exec gas textpc%L.numericPop_28 s) e)
    (le : budget st ys ≤ need) (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (result e (args ys)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have final : region.cut textpc%L.atomEnd = true := by decide +kernel
  cases out with
  | ok fr val path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
      (path.trans (Block.exit final need t))
    have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    exact cont used (h.move fr after kept) ⟨.num val,fun _ => nofun⟩ le
  | error fr path =>
    have err : region.cut textpc%L.overflow = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
      (path.trans (Block.exit err need t))
    have after : At n textpc%L.overflow t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    exact (h.move fr after kept).active.fail repair .overflow pending (by unfold budget at le;omega)
  | warning fr column val path =>
    unfold Spec.emit exec at path
    rw [Block.exit final need t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region := region) h.machine.rep path
    have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same,warns]
    exact Interactive.Entry.output_match _
      (cont used (h.update fr after kept 0 (Nat.zero_le _) column) ⟨.num val,fun _ => nofun⟩ le)

theorem applied (repair : Correction P) : Group.Applied P (some kind) := by
  intro w shadow env r loc lines last dst st n xs ys s m v gas pending k used h val tag ready enough cont
  cases v with
  | str str =>
    exact False.elim (by cases kind <;> contradiction)
  | num v =>
    have holds : Holds s v := by cases val.result with | num a => exact a
    have dest : s.get .X8 = width kind := tag.trans (by cases kind <;> rfl)
    obtain ⟨g,rfl⟩ := splitGas gas 403
    obtain ⟨i,t,le,out⟩ := atomSite.run holds dest g
    have pc : Stack.dest (Group.code (some kind)) = textpc%L.numericPop_28 := by cases kind <;> rfl
    rw [pc] at h
    exact delivery repair pending k used h out (by omega) cont

end Convert

end GWBasic.Proofs.Text.Expression
