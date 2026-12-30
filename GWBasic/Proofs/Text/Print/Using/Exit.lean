import GWBasic.Proofs.Text.Print.Using.Read
import GWBasic.Proofs.Text.Print.Using.List
import GWBasic.Proofs.Text.Print.End

/-! Both exits release the entire 64-byte format frame before resuming the ordinary PRINT and statement continuations. -/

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


theorem pop (h : View w env shadow r loc lines stop n xs pc s m)
    (jump : Block.atInstruction (pc+4) s = .ok (.internal,located dst s)) (gas : Nat)
    (op : opcode pc = Expression.Calls.pop 64 := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel)
    (plain : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ u, Focus w env shadow r loc lines stop n xs dst s u ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,stack,k,_,eb⟩ := Expression.Calls.adjust (cap:=262144) (q:=262144) h.machine h.stack
    (by decide) (by decide) (by decide) (by rw [op]; exact Expression.Calls.add h.stack 64 _) (gas+1)
    code next (by rw [op];exact nofun)
  obtain ⟨u,last,ku,eu⟩ := hb.step jump gas plain
  have f : Frame s s [] := .refl
  have all := k.trans (Expression.Calls.Preserved.upper ku)
  exact ⟨u,⟨h.ok,h.input,h.source,all.active h.active f last (stack.keep ku),h.cursor,
    last.area.count,h.capacity⟩,eb.trans eu⟩

theorem trailing (h : View w env shadow r loc lines stop n xs textpc%L.usingEnd s m)
    (done : args xs = []) (enough : 2000008 ≤ gas) :
    Matches (Related P) (Evaluation.resume loc lines (rest xs) env (env.state w pending) ())
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨u,last,eq⟩ := pop h (textstep%L.usingEnd_4 _) j
  rw [eq]
  exact after last done (by omega)

theorem newline {steps : List Nat}
    (h : View w env shadow r loc lines stop n xs textpc%L.fieldOutput_64 s m)
    (enough : 2000038 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (ending env.width raw (args xs))
      (next w env.width fmt steps loc (Evaluation.resume loc lines (rest xs))))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨u,last,eq⟩ := pop h (textstep%L.fieldOutput_68 _) j
  rw [eq,endLine]
  apply printed last (by omega)
  intro t z l ready low
  rw [Evaluation.checkEnd]
  exact Evaluation.finishStatement ready.ok ready.input.toTail ready.input.aligned ready.source
    ready.active ready.cursor pending low

end GWBasic.Proofs.Text.Print.Using
