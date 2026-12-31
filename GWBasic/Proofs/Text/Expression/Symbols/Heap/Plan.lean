import GWBasic.Proofs.Text.Expression.Symbols.Heap.Amount

/-! Compute the size and load the old head. A null link uses the empty heap ceiling. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put)
open Kraken.AArch64 (MachineData MachineState)
open Statement (Fragment)
open Spec (Code Symbol)
open Calls (Space Slot)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData}
  {gas n a p last : Nat} {r : Fragment} {xs : Code} {b : UInt8} {st : Stack} {sym : Symbol}
  {ix : List Nat} {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (occupied)
open ImageIndex (opcode)

variable {row : Binding} {older : List Binding} {x : Word} {ptr : Nat} {ctx : Context st dst ret}
  {done : Action.Done (Binding × Nat)}

verify_text L.cellSize_12 .. L.cellSize_20
verify_text L.haveTop .. L.haveTop_12

theorem calculate (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs textpc%L.sizeSymbol s m) (q : Query ptr dim sym ix s) (lim : Indices ix) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
      n xs amountPC t u ∧ Query ptr dim sym ix t ∧ Amount sym ix t ∧
      Console.cycle .terminal (gas+10) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have sp : Space m.data ctx.p := Space.live h
  obtain ⟨first,z⟩ := Calls.retrieve h
  obtain ⟨second,_⟩ := Calls.retrieve z
  have one : Slot m.data (ctx.p+64) (.ofNat 64 (sub ix 0)) := first
  have two : Slot m.data (ctx.p+72) (.ofNat 64 (sub ix 1)) := second
  obtain ⟨b,hb,kb,eb⟩ := Calls.two h.machine sp .X20 .X21 64 one two (gas+9)
  let a := (s.put .X20 (.ofNat 64 (sub ix 0))).put .X21 (.ofNat 64 (sub ix 1))
  have fa : Frame s a allocating := by keep_registers
  obtain ⟨t,ft,out,path⟩ := amountPath (s:=a) (by simp [a,get_put]) (by simp [a,get_put]) (q.keep fa).kind lim
  obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk path gas
  exact ⟨g,t,u,le,h.move (fa.trans ft) hu (kb.trans ku),q.keep (fa.trans ft),out,eb.trans eu⟩

set_option maxHeartbeats 1500000 in
theorem readHead (base : d.regs.X26 = 65536) (h : HasWord d 65952 a) :
    Machine.cpu ImageIndex.code.labels ⟨d,amountPC⟩ (opcode amountPC) =
      .ok ⟨CPU.assign d .X22 (.ofNat 64 a),textpc%L.cellSize_12⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 416))
    .W64 (fun x u => .done ⟨CPU.assign u .X22 x,textpc%L.cellSize_12⟩)) = _
  rw [base]
  exact Calls.load h (fun x u => .done ⟨CPU.assign u .X22 x,textpc%L.cellSize_12⟩)

theorem ceilingPath (ptr : s.get .X22 = .ofNat 64 (Variables.address env.bindings))
    (fit : occupied env.bindings ≤ 60300) :
    ∃ t, Frame s t [.X19] ∧ t.get .X19 = .ofNat 64 (ceiling env) ∧
      Path 3 textpc%L.cellSize_12 s textpc%L.haveTop t := by
  have p := steps% L.cellSize_12 .. L.cellSize_16 from s
  cases eq : env.bindings with
  | nil =>
    have zero : s.get .X22 = 0 := by rw [ptr,eq];rfl
    rw [ite_eq_right (by simp [get_put,zero])] at p
    have q := extendStep p (textstep%L.cellSize_20 _)
    refine ⟨_,by keep_registers,?_,q⟩
    rw [get_put,ite_eq_left rfl,ceiling,eq]
    rfl
  | cons row older =>
    have pos : s.get .X22 = .ofNat 64 (ceiling env) := by rw [ptr,ceiling,eq];rfl
    have nonzero : s.get .X22 ≠ 0 := by
      rw [pos,ceiling,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
      change _ ≠ 0
      omega
    rw [ite_eq_left (by simp [get_put];exact nonzero)] at p
    exact ⟨_,Frame.refl.put (by decide),by rw [get_put,ite_eq_left rfl];exact pos,p.extend (by decide)⟩

end Heap
end GWBasic.Proofs.Text.Expression.Symbols
