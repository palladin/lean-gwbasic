import GWBasic.Proofs.Text.Print.Using.Margins

/-! Record the length of the initial literal, remember the first hash in X8 and initialize the fractional counter. -/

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


theorem storeBefore (h : View w env shadow r loc lines stop n xs textpc%L.fieldStartMask s m)
    (slot : StringAt m.data p mask) (saved : Slot m.data sp (address p+1))
    (base : s.get .X17 = address p+1) (pos : s.get .X5 = fieldAddress p mask) (gas : Nat) :
    ∃ t u, Frame s t [.X0,.X8,.X7] ∧ View w env shadow r loc lines stop n xs textpc%L.fieldHashes t u ∧
      Left p mask u.data ∧ t.get .X8 = t.get .X5 ∧ t.get .X7 = 0 ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.fieldStartMask _) (gas+3)
  rw [BitVec.shiftLeft_zero] at hb
  let a := s.put .X0 (s.get .X5-s.get .X17)
  have f : Frame s a [.X0,.X8,.X7] := Frame.refl.put (by decide)
  have ready := h.move f hb kb
  obtain ⟨d,hd,stack,k,len,keep,ed⟩ := Expression.Calls.saveWord ready.machine ready.stack (.reg .X0) 8
    (cap:=262144) (by decide) (by decide) (gas+2)
  have size : a.get .X0 = .ofNat 64 (literal mask.toList).length := by
    rw [show a.get .X0 = s.get .X5-s.get .X17 by simp [a,get_put],pos,base,fieldAddress,
      BitVec.add_comm (address p+1),BitVec.add_sub_cancel]
  rw [Expression.Calls.value,size] at len
  have left : Left p mask d.data :=
    ⟨k.string (slot.keep kb),keep _ _ (by decide) (by decide) (saved.keep (by decide) kb (by decide)),len⟩
  obtain ⟨e,he,ke,ee⟩ := hd.step (textstep%L.fieldStartMask_8 _) (gas+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.fieldStartMask_12 _) gas
  have ft : Frame a ((a.put .X8 (a.get .X5)).put .X7 0) [.X0,.X8,.X7] :=
    (Frame.refl.put (by decide)).put (by decide)
  exact ⟨_,u,f.trans ft,(ready.same hd stack k).move ft last (ke.trans ku),left.keep (ke.trans ku),
    by simp [get_put],by simp [get_put],by rw [eb,ed,ee,eu]⟩

theorem parseRun (h : View w env shadow r loc lines stop n xs textpc%L.fieldStartMask s m)
    (slot : StringAt m.data p mask) (saved : Slot m.data sp (address p+1))
    (base : s.get .X17 = address p+1) (pos : s.get .X5 = fieldAddress p mask)
    (win : Window s m.data (atField mask.toList)) (hit : atField mask.toList = '#'::cs)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ View w env shadow r loc lines stop n xs
      (if fieldWidth (atField mask.toList) ≤ 24 then textpc%L.maskEnd_20 else textpc%L.illegal) t u ∧
      Both p mask u.data ∧ t.get .X8 = .ofNat 64 (fieldWidth (atField mask.toList)) ∧
      t.get .X7 = .ofNat 64 (decimals (afterWhole (atField mask.toList)) - 1) ∧
      Console.cycle .terminal (gas+4095) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,b,fr,ha,left,init,zero,eb⟩ := storeBefore h slot saved base pos (gas+4091)
  rw [eb]
  exact measure ha left hit ((fr.reg _ (by decide)).trans pos) init zero
    (by rw [fr.reg _ (by decide),fr.reg _ (by decide),win.limit]) gas

end GWBasic.Proofs.Text.Print.Using
