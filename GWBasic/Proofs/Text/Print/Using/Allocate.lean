import GWBasic.Proofs.Text.Print.Using.Begin

/-! Enter the format frame, save the first literal pointer, and locate the first hash within the mask's length byte. -/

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


theorem allocate (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_28 s m) (gas : Nat) :
    ∃ u, View w env shadow r loc lines stop n xs textpc%L.usingCommand_32 s u ∧
      Expression.Calls.Preserved 262144 m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have space : Space m.data 262144 := by
    refine ⟨by rw [h.active.here.stack];rfl,by decide,by decide,by decide,?_⟩
    intro i lo hi
    exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)
  have op : opcode textpc%L.usingCommand_28 = Expression.Calls.push 64 := rfl
  obtain ⟨u,last,stack,k,_,eq⟩ := Expression.Calls.adjust (cap:=262144) (q:=sp) h.machine space
    (by decide) (by decide) (by decide)
    (by rw [op];exact Expression.Calls.sub (off:=64) space (by decide) _) gas
  exact ⟨u,⟨h.ok,h.input,h.source,k.active h.active (rs:=[]) .refl last stack,h.cursor,last.area.count,h.capacity⟩,k,eq⟩

theorem saveBase (h : Focus w env shadow r loc lines stop n xs textpc%L.usingCommand_28 s m)
    (slot : StringAt m.data p mask) (ptr : s.get .X17 = address p)
    (size : s.get .X3 = .ofNat 64 mask.length) (gas : Nat) :
    ∃ t u, View w env shadow r loc lines stop n xs textpc%L.maskPrefix t u ∧
      StringAt u.data p mask ∧ Slot u.data sp (address p+1) ∧ t.get .X17 = address p+1 ∧
      t.get .X5 = address p+1 ∧ Window t u.data mask.toList ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := allocate h (gas+4)
  obtain ⟨b,hb,kb,eb⟩ := ha.machine.step (textstep%L.usingCommand_32 _) (gas+3)
  let t1 := s.put .X17 (s.get .X17+1)
  have f : Frame s t1 [.X17] := Frame.refl.put (by decide)
  have start := ha.move f hb kb
  obtain ⟨d,hd,stack,kd,base,_,ed⟩ := Expression.Calls.saveWord start.machine start.stack (.reg .X17) 0
    (cap:=262144) (by decide) (by decide) (gas+2)
  have here := start.same hd stack kd
  rw [Expression.Calls.value,show t1.get .X17 = address p + 1 by simp [t1,get_put,ptr]] at base
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.usingCommand_40 _) (gas+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.usingCommand_44 _) gas
  simp only [BitVec.shiftLeft_zero,get_put,reduceCtorEq,ite_false] at last
  let t := (t1.put .X5 (t1.get .X17)).put .X3 (t1.get .X3+t1.get .X17)
  have ft : Frame t1 t [.X5,.X3] := (Frame.refl.put (by decide)).put (by decide)
  have k := ke.trans ku
  have res := (kd.string ((ka.string slot).keep kb)).keep k
  have pos : t.get .X5 = address p+1 := by simp [t,t1,get_put,ptr]
  refine ⟨t,u,here.move ft last k,res,base.keep (by decide) k (by decide),
    by simp [t,t1,get_put,ptr],pos,⟨?_,?_,?_⟩,by rw [ea,eb,ed,ee,eu]⟩
  · rw [pos];exact buffer res
  · simp only [t,t1,get_put,ite_true,reduceCtorEq,ite_false,size,String.length_toList]
    exact BitVec.add_comm _ _
  rw [String.length_toList];exact slot.short

end GWBasic.Proofs.Text.Print.Using
