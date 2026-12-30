import GWBasic.Proofs.Text.Print.Using.View

/-! Saving the current numeric buffer in the final two stack words preserves the six words used by every subsequent item. -/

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


theorem Resident.save (r : Resident pat n d) (k : Expression.Calls.Preserved 262144 d e)
    (keep : ∀ i w, i+8 ≤ 262144 → (i+8 ≤ sp+48 ∨ sp+48+16 ≤ i) →
      Slot d i w → Slot e i w) : Resident pat n e := by
  refine ⟨k.string r.slot,r.earlier,by decide,by decide,by decide,?_⟩
  intro i w mem
  obtain ⟨lo,hi,read⟩ := r.native.saved i w mem
  refine ⟨lo,hi,keep i w hi (.inl ?_) read⟩
  simp only [Pattern.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  omega

theorem saveField (h : View w env shadow r loc lines stop n xs textpc%L.fieldOutput s m)
    (res : Resident pat n m.data) (num : Sized s str.toList) (size : str.length ≤ 93) (gas : Nat) :
    ∃ u, View w env shadow r loc lines stop n xs textpc%L.fieldOutput_4 s u ∧ Ready pat n str u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,last,stack,k,ptr,len,keep,eq⟩ := Expression.Calls.store h.machine h.stack .X19 .X6 48
    (cap:=262144) (by decide) (by decide) gas
  rw [num.ptr] at ptr
  rw [num.len,String.length_toList] at len
  have buf := num.toSuffix.buffer (by rw [String.length_toList];omega) (last.rep.state.data.pc s.pc)
  have f : Frame s s [] := .refl
  exact ⟨u,⟨h.ok,h.input,h.source,k.active h.active f last stack,h.cursor,last.area.count,h.capacity⟩,
    ⟨res.save k keep,stack,ptr,len,buf,size⟩,eq⟩

theorem printField (h : View w env shadow r loc lines stop n xs textpc%L.fieldOutput s m)
    (res : Resident pat n m.data) (num : Sized s str.toList) (size : str.length ≤ 93) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ View w
      (moved env env.width (pat.item str).length (Width.range (Terminal.widthOf h.active.saved.persistent)))
      shadow r loc lines stop n xs textpc%L.fieldOutput_48 t u ∧ Resident pat n u.data ∧
      Console.cycle .terminal (gas+24528) (.running none m) =
        output (beforeRow env.width env.column (pat.item str).length)
          (output (rendered (pat.item str).toList) (Console.cycle .terminal g (.running none u))) := by
  obtain ⟨b,hb,ready,eb⟩ := saveField h res num size (gas+24527)
  have cfg := Terminal.widthOf hb.active.saved.persistent
  obtain ⟨g,t,u,low,fr,last,pos,ku,eu⟩ := display hb.machine ready
    (by rw [num.len,String.length_toList]) cfg hb.active.column env.bound gas
  exact ⟨g,t,u,low,hb.update fr last ku _ (bounded (Width.range cfg) env.bound) pos,
    ready.toResident.keep ku,by rw [eb,eu]⟩

end GWBasic.Proofs.Text.Print.Using
