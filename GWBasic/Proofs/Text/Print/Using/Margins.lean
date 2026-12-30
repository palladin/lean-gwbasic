import GWBasic.Proofs.Text.Print.Using.Width

/-! At the end of the scan, subtract the cursor from the end of the mask and save the suffix pointer and length as a pair. -/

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


theorem storeAfter (h : View w env shadow r loc lines stop n xs textpc%L.maskEnd s m)
    (saved : Left p mask m.data)
    (win : Window s m.data (afterField (atField mask.toList))) (pos : s.get .X5 = tailAddress p mask)
    (gas : Nat) :
    ∃ t u, Frame s t [.X3] ∧ View w env shadow r loc lines stop n xs textpc%L.maskEnd_8 t u ∧
      Both p mask u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.maskEnd _) (gas+1)
  rw [BitVec.shiftLeft_zero] at hb
  let t := s.put .X3 (s.get .X3-s.get .X5)
  have f : Frame s t [.X3] := Frame.refl.put (by decide)
  have ready := h.move f hb kb
  obtain ⟨u,last,stack,k,ptr,len,keep,eq⟩ := Expression.Calls.store ready.machine ready.stack .X5 .X3 16
    (cap:=262144) (by decide) (by decide) gas
  rw [f.reg _ (by decide),pos] at ptr
  rw [show t.get .X3 = s.get .X3-s.get .X5 by simp [t,get_put],win.limit,BitVec.add_comm,BitVec.add_sub_cancel] at len
  have before := saved.keep kb
  exact ⟨t,u,f,ready.same last stack k,⟨⟨k.string before.slot,keep _ _ (by decide) (by decide) before.ptr,
    keep _ _ (by decide) (by decide) before.len⟩,ptr,len⟩,eb.trans eq⟩

theorem measure (h : View w env shadow r loc lines stop n xs textpc%L.fieldHashes s m)
    (saved : Left p mask m.data) (hit : atField mask.toList = '#'::cs)
    (ptr : s.get .X5 = fieldAddress p mask) (init : s.get .X8 = s.get .X5) (zero : s.get .X7 = 0)
    (limit : s.get .X3 = s.get .X5+.ofNat 64 (atField mask.toList).length) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ View w env shadow r loc lines stop n xs
      (if fieldWidth (atField mask.toList) ≤ 24 then textpc%L.maskEnd_20 else textpc%L.illegal) t u ∧
      Both p mask u.data ∧ t.get .X8 = .ofNat 64 (fieldWidth (atField mask.toList)) ∧
      t.get .X7 = .ofNat 64 (decimals (afterWhole (atField mask.toList)) - 1) ∧
      Console.cycle .terminal (gas+4091) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have short : (atField mask.toList).length < 256 := by
    rw [atField,List.length_drop,String.length_toList]
    have := saved.slot.short;omega
  have win : Window s m.data ('#'::cs) := by
    rw [←hit]
    refine ⟨?_,?_,short⟩
    · rw [ptr];exact dropBuffer (buffer saved.slot) _
    exact limit
  obtain ⟨l,a,b,lo,fa,ha,buf,pos,val,kb,eb⟩ := digitsRun h.machine win zero (gas+5)
  rw [←hit] at buf pos val
  have addr : a.get .X5 = tailAddress p mask := by rw [pos,ptr];rfl
  obtain ⟨i,rfl⟩ := splitGas l 5
  obtain ⟨c,d,fc,hc,both,ed⟩ := storeAfter (h.move fa ha kb) (saved.keep kb) buf addr (i+3)
  have dist : c.get .X5 = c.get .X8 + .ofNat 64 (fieldWidth (atField mask.toList)) := by
    rw [fc.reg _ (by decide),fc.reg _ (by decide),fa.reg .X8 (by decide),init,pos]
  obtain ⟨t,u,ft,last,size,ku,eu⟩ := compareWidth hc dist (by have := fieldBound (atField mask.toList);omega) i
  exact ⟨i,t,u,by omega,last,both.keep ku,size,(ft.reg _ (by decide)).trans ((fc.reg _ (by decide)).trans val),
    by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print.Using
