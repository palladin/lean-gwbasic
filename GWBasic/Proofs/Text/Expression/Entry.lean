import GWBasic.Proofs.Text.Expression.Registers

/-! Enter the typed expression routine from any BL atom. The caller
is saved in X28, and X6 points to the empty operator stack. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC)

verify_text L.atom .. L.atom_20

structure Init (s : CPU.State) : Prop where
  sign : s.get .X23 = 0
  mantissa : s.get .X17 = 0
  width : s.get .X15 = 2
  exponent : s.get .X14 = 0

abbrev startRegs : List XReg := [.X30,.X28,.X6,.X23,.X17,.X15,.X14]

theorem enter (h : At n pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.atom (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ pollPC := by decide +kernel) :
    ∃ t u, Frame s t startRegs ∧ At n textpc%L.unary t u ∧ Init t ∧
      t.get .X6 = 64000 ∧ CPU.returnPC t .X28 = dst ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  let c := a.put .X28 (a.get .X30)
  let d := c.put .X6 64000
  let e := d.put .X23 0
  let f := e.put .X17 0
  let z := f.put .X15 2
  let t := z.put .X14 0
  have fr : Frame s t startRegs := by
    unfold t z f e d c a
    repeat' first | exact Frame.refl | apply Frame.put | decide
  obtain ⟨u,h1,k1,x1⟩ := h.step bl (gas+6) plain
  obtain ⟨v,h2,k2,x2⟩ := h1.step (textstep%L.atom a) (gas+5)
  obtain ⟨w,h3,k3,x3⟩ := h2.step (textstep%L.atom_4 c) (gas+4)
  obtain ⟨b,h4,k4,x4⟩ := h3.step (textstep%L.atom_8 d) (gas+3)
  obtain ⟨p,h5,k5,x5⟩ := h4.step (textstep%L.atom_12 e) (gas+2)
  obtain ⟨q,h6,k6,x6⟩ := h5.step (textstep%L.atom_16 f) (gas+1)
  obtain ⟨y,h7,k7,x7⟩ := h6.step (textstep%L.atom_20 z) gas
  refine ⟨t,y,fr,h7,?_,?_,?_,
    (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7,
    (((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7⟩
  · constructor <;> simp [t,z,f,e,d,c,a,get_put]
  · simp [t,z,f,e,d,c,a,get_put]
  · simp [CPU.returnPC,t,z,f,e,d,c,a,get_put]

end GWBasic.Proofs.Text.Expression.Temps
