import GWBasic.Proofs.Text.Print.Using.View
import GWBasic.Proofs.Text.Print.Cost

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame splitGas)
open Kraken.AArch64 (MachineState MachineData)
open Expression.Calls (Slot)
open Entry.Flow (size)
open Statement (Fragment)
open Expression (Stack args budget Success Top Consumed)
open Expression.Temps (Kept)
open Spec (Code)
open Spec.Session (perform)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k width len : Nat} {pc dst : Int64}
  {b : UInt8} {d e : MachineData} {a : CPU.State} {pat : Pattern} {str : String}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}

/-! Saving the current numeric buffer in the final two stack words preserves the six words used by every subsequent item. -/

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

/-! While evaluating another item, the format string must be older than every temporary allocated by the expression. Its stack slots belong to the caller. -/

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
