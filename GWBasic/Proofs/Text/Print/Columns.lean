import GWBasic.Proofs.Text.Print.Row
import GWBasic.Proofs.Interactive.Display.Measure

/-! The reservation routine uses a remainder in the range 0 through width minus one. Its column register instead ranges from 1 through width after a nonempty item. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}


verify_text L.beginItem .. L.beginItem
verify_text L.itemReady .. L.itemReady
verify_text L.reserveItem .. L.reserveItem_32
verify_text L.resetMargin .. L.addWidth_20

abbrev rowRegs : List XReg := [.X0,.X13,.X20,.X22,.X28,.X30]

private theorem arithmetic (range : cols = 40 ∨ cols = 80) (bound : col ≤ 80)
    (small : len ≤ 512) (pos : 0 < len) :
    let a := BitVec.ofNat 64 col + BitVec.ofNat 64 len - 1
    let w := BitVec.ofNat 64 cols
    a - a / w * w + 1 = .ofNat 64 ((col+len-1)%cols+1) := by
  dsimp only
  have sub : BitVec.ofNat 64 (col+len) - 1 = .ofNat 64 (col+len-1) :=
    BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) (by omega)
  rw [←BitVec.ofNat_add,sub]
  let v := col+len-1
  have fit : v < 2^64 := by unfold v;omega
  have div : BitVec.ofNat 64 v / BitVec.ofNat 64 cols = BitVec.ofNat 64 (v / cols) :=
    Entry.Display.Extended.divNat fit (by omega)
  change BitVec.ofNat 64 v - _ * _ + 1 = .ofNat 64 (v%cols+1)
  have size := Nat.mod_add_div v cols
  rw [Nat.mul_comm] at size
  rw [div,←BitVec.ofNat_mul,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
    show v - v/cols*cols = v%cols by omega,BitVec.ofNat_add];rfl

theorem addWidth (h : At n textpc%L.addWidth s m)
    (width : s.get .X22 = .ofNat 64 cols) (pos : s.get .X13 = .ofNat 64 col)
    (count : s.get .X6 = .ofNat 64 len) (range : cols = 40 ∨ cols = 80)
    (bound : col ≤ 80) (small : len ≤ 512) (nonzero : 0 < len) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t rowRegs ∧ At n (CPU.returnPC s .X28) t u ∧
      t.get .X13 = .ofNat 64 ((col+len-1)%cols+1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have trace := steps% L.addWidth .. L.addWidth_20 from s
  obtain ⟨g,u,low,last,kept,eq⟩ := h.walk trace gas
  simp only [CPU.returnPC,get_put,ite_false,reduceCtorEq] at last
  refine ⟨g,_,u,low,?_,last,?_,kept,eq⟩
  · keep_registers
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,width,pos,count,BitVec.shiftLeft_zero]
    exact arithmetic range bound small nonzero

end GWBasic.Proofs.Text.Print
