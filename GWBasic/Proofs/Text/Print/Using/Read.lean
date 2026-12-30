import GWBasic.Proofs.Text.Print.Using.Save
import GWBasic.Proofs.Text.Print.Cost

/-! While evaluating another item, the format string must be older than every temporary allocated by the expression. Its stack slots belong to the caller. -/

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


def frame (pat : Pattern) (n credit : Nat) (env : Runtime) (s : CPU.State) (d : MachineData) : Stack :=
  {Evaluation.outer env s d with credit, floor := n, saved := [(pat.key,pat.mask)], sp, slots := pat.slots}

theorem readItem (h : View w env shadow r loc lines stop n xs textpc%L.usingItem s m)
    (res : Resident pat n m.data) (pending : Spec.Pending) (done : Success)
    (enough : cost xs+100000 ≤ gas)
    (cont : ∀ {e ys t u count d g}, Consumed xs ys →
      View w e shadow r loc lines stop count ys textpc%L.usingItem_4 t u →
      Resident pat count u.data → Expression.Returned t u.data d → e.width = env.width →
      cost ys + 99959 ≤ g →
      Matches (Related P) (done e (e.state w pending) (d,args ys))
        (Console.cycle .terminal g (.running none u))) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  let st := frame pat n (10000*(args xs).length+100000) env s m.data
  have pay : budget st xs+67 ≤ gas := by
    simp only [cost,budget,st,frame] at enough ⊢
    omega
  obtain ⟨j,rfl⟩ := splitGas gas 7
  obtain ⟨a,b,fr,last,init,empty,ret,upper,eq⟩ := Expression.Temps.enter h.machine
    (dst:=textpc%L.usingItem_4) (textstep%L.usingItem _) j
  have ready := res.keep upper
  have top : Top w env shadow r loc lines stop textpc%L.usingItem_4 st n xs textpc%L.unary a b := by
    refine ⟨h.ok,h.input,h.source.keep fr,(Kept.upper (n:=n) upper).active fr h.active last,
      Control.Reference.keep h.cursor fr,last.area.count,h.capacity,
      ⟨bytesAt.nil,empty,Nat.le_refl _,?_,ready.native⟩,?_,ret,?_,⟨?_,?_⟩⟩
    · intro i str mem
      obtain ⟨rfl,rfl⟩ : i = pat.key ∧ str = pat.mask := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨ready.earlier,ready.slot⟩
    · have := h.input.length
      change 2 * 0 + 11 * (args xs).length ≤ 11 * 255
      omega
    · have := h.input.length
      change 196608 + 256 + 128 * (args xs).length ≤ 262080
      omega
    · intro x ex;cases Option.some.inj ex;exact fr.reg _ (by decide)
    intro e d ex
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ex)
    exact ⟨.start,.start (h.machine.rep.state.data.pc s.pc) (.upper upper) (.same fr.mem)⟩
  rw [eq]
  apply Evaluation.evaluate top init rfl pending done h.input.spaces (by omega)
  intro e ys t u count d g used endAt result left
  obtain ⟨lt,slot⟩ := endAt.stack.saved pat.key pat.mask (List.mem_singleton_self _)
  have again : Resident pat count u.data :=
    ⟨slot,Nat.lt_of_lt_of_le lt endAt.stack.floor,endAt.stack.native⟩
  apply cont used ⟨endAt.ok,endAt.input,endAt.source,endAt.active,endAt.cursor,endAt.counter,endAt.capacity⟩
    again result.result (Terminal.width_kept (endAt.saved.history _ _ rfl).1)
  have := used.shorter
  simp only [cost,budget,st,frame] at left ⊢
  omega

end GWBasic.Proofs.Text.Print.Using
