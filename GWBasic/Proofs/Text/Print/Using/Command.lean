import GWBasic.Proofs.Text.Print.Using.Require
import GWBasic.Proofs.Text.Print.Special

/-! PRINT USING from the mask expression to the next statement. Both direct execution and stored programs use this case. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}

open ImageIndex (opcode codeSize)
variable {pat : Pattern} {off cols col : Nat} {str : String}

open Entry.Flow (head packed size)
open Entry.Store.Extended (CodeOK)
open Entry.Packed (Holds)
open Statement (Fragment Cursor)
open Expression (Stack args rest budget Input Success Top Consumed)
open Expression.Temps (Kept Count skipCost)
open Spec (Code Datum)
open Spec.Session (perform lift)
open Evaluation (Focus)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys raw tail : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

variable {mask : String} {ls : List Char}

open Expression (address StringAt)


theorem maskValue {x : Datum} (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_8 s m)
    (value : Expression.ValueAt 0 n s m.data x) (enough : cost xs + 6010 ≤ gas) :
    Matches (Related P) (maskRead w env.width loc (Evaluation.resume loc lines (rest xs))
      env (env.state w pending) (x,args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  have := Print.base (xs:=xs)
  cases value.result with
  | num held =>
    obtain ⟨j,rfl⟩ := splitGas gas 3
    obtain ⟨t,u,_,_,ready,_,eq⟩ := Expression.Pointer.call h.active
      (dst:=textpc%L.usingCommand_12) (textstep%L.usingCommand_8 _) j
    have no : ¬(s.get .X15 == 1) = true := by
      rw [held.width_eq]
      cases Spec.Value.kind _ <;> decide
    rw [ite_eq_right no] at ready
    rw [eq]
    exact ready.fail Control.Repair.correction .typeMismatch pending (by omega)
  | @str mask tag slot =>
    obtain ⟨j,rfl⟩ := splitGas gas 7
    obtain ⟨t,u,fr,last,ptr,size,k,eq⟩ := stringLength h (reg:=.X3) (dst:=textpc%L.usingCommand_12)
      (textstep%L.usingCommand_8 _) tag slot j
    rw [eq]
    exact checkMask (h.move fr last k) (slot.keep k) (value.slot mask rfl).2 ptr size (by omega)

theorem formatted : Formatted P := by
  intro w env shadow r loc lines stop n xs s m gas raw h trim pending enough
  rw [setup]
  apply Print.readItem h trim pending _ (dst:=textpc%L.usingCommand_8) (textstep%L.usingCommand_4 _) (by omega)
  intro e ys t u count d g used top result wide pay
  rw [←wide,←used.next]
  exact maskValue (Evaluation.focus top) result (by omega)

end GWBasic.Proofs.Text.Print.Using
