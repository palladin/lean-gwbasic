import GWBasic.Proofs.Text.Print.Using.Slots

/-! The machine subtracts the starting address from the end of the field and tests the full width before saving it and the fractional count. -/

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


theorem compareWidth (h : View w env shadow r loc lines stop n xs textpc%L.maskEnd_8 s m)
    (wide : s.get .X5 = s.get .X8 + .ofNat 64 width) (small : width ≤ 256) (gas : Nat) :
    ∃ t u, Frame s t [.X8] ∧ View w env shadow r loc lines stop n xs
      (if width ≤ 24 then textpc%L.maskEnd_20 else textpc%L.illegal) t u ∧
      t.get .X8 = .ofNat 64 width ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.maskEnd_8 _) (gas+2)
  rw [BitVec.shiftLeft_zero] at hb
  let a := s.put .X8 (s.get .X5-s.get .X8)
  have size : a.get .X8 = .ofNat 64 width := by
    rw [show a.get .X8 = s.get .X5-s.get .X8 by simp [a,get_put],wide,BitVec.add_comm,BitVec.add_sub_cancel]
  let t := compared a .X8 24
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.maskEnd_12 a) (gas+1)
  obtain ⟨u,last,k,eq⟩ := hd.step (textstep%L.maskEnd_16 t) gas
  have cmp : (t.ge && !t.equal) = true ↔ 24 < width := Terminal.higher small (by decide) size
  simp only [cmp,←Nat.not_le,ite_not] at last
  have fr : Frame s t [.X8] := (Frame.refl.put (by decide)).cmp
  have upper := kb.trans (kd.trans k)
  exact ⟨t,u,fr,h.move fr last upper,size,upper,by rw [eb,ed,eq]⟩

theorem storeFormat (h : View w env shadow r loc lines stop n xs textpc%L.maskEnd_20 s m)
    (saved : Both p mask m.data) (old : p.toNat < n) (ok : fieldWidth (atField mask.toList) ≤ 24)
    (wide : s.get .X8 = .ofNat 64 (fieldWidth (atField mask.toList)))
    (frac : s.get .X7 = .ofNat 64 (decimals (afterWhole (atField mask.toList))-1)) (gas : Nat) :
    ∃ u, View w env shadow r loc lines stop n xs textpc%L.maskEnd_24 s u ∧
      Resident (pattern p mask ok) n u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,last,stack,k,wi,pl,keep,eq⟩ := Expression.Calls.store h.machine h.stack .X8 .X7 32
    (cap:=262144) (by decide) (by decide) gas
  rw [wide] at wi
  rw [frac] at pl
  refine ⟨u,h.same last stack k,assembled ok old ?_ wi pl,eq⟩
  exact ⟨⟨k.string saved.slot,keep _ _ (by decide) (by decide) saved.ptr,
    keep _ _ (by decide) (by decide) saved.len⟩,
    keep _ _ (by decide) (by decide) saved.last,keep _ _ (by decide) (by decide) saved.size⟩

end GWBasic.Proofs.Text.Print.Using
