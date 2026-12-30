import GWBasic.Proofs.Text.Expression.Calls.Delimiter
import GWBasic.Proofs.Text.Expression.Entry

/-! An argument saves its link in X28, pushes a zero tag and starts a fresh operand. -/

namespace GWBasic.Proofs.Text.Expression.Calls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At Area)
open ImageIndex (opcode codeSize)
open Machine (reg)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {p q off n cap gas : Nat} {pc dst : Int64} {x y : Word} {r a b : XReg}


open Temps (Init)
open Interactive.Entry (get_write)

verify_text L.argument .. L.argument
verify_text L.argument_8 .. L.argument_28

theorem jump (h : At n pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.argument (s.put .X30 dst.toUInt64.toBitVec)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Frame s t [.X28,.X30] ∧ At n textpc%L.argument_4 t u ∧ CPU.returnPC t .X28 = dst ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  obtain ⟨b,hb,kb,x⟩ := h.step bl (gas+1) plain
  obtain ⟨u,last,k,y⟩ := hb.step (textstep%L.argument a) gas
  exact ⟨_,u,(Frame.refl.put (by decide)).put (by decide),last,by simp [CPU.returnPC,get_put,a],
    kb.trans k,x.trans y⟩

abbrev changes : List XReg := [.X6,.X23,.X17,.X15,.X14]

theorem startOperand (h : At n textpc%L.argument_4 s m)
    (addr : s.get .X6 = .ofNat 64 p) (fit : p < 65536) (gas : Nat) :
    ∃ t u, Frame (s.write (.ofNat 64 p) 0) t changes ∧ At n textpc%L.unary t u ∧ Init t ∧
      t.get .X6 = .ofNat 64 (p+1) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.write (.ofNat 64 p) 0
  let c := a.put .X6 (a.get .X6 + 1)
  let d := c.put .X23 0
  let e := d.put .X17 0
  let f := e.put .X15 2
  let t := f.put .X14 0
  have fr : Frame a t changes := by
    unfold t f e d c
    repeat' first | exact Frame.refl | apply Frame.put | decide
  obtain ⟨u,h1,k1,x1⟩ := delimiter h addr fit (gas+6)
  obtain ⟨v,h2,k2,x2⟩ := h1.step (textstep%L.argument_8 a) (gas+5)
  obtain ⟨w,h3,k3,x3⟩ := h2.step (textstep%L.argument_12 c) (gas+4)
  obtain ⟨b,h4,k4,x4⟩ := h3.step (textstep%L.argument_16 d) (gas+3)
  obtain ⟨i,h5,k5,x5⟩ := h4.step (textstep%L.argument_20 e) (gas+2)
  obtain ⟨j,h6,k6,x6⟩ := h5.step (textstep%L.argument_24 f) (gas+1)
  obtain ⟨y,h7,k7,x7⟩ := h6.step (textstep%L.argument_28 t) gas
  refine ⟨t,y,fr,h7,?_,?_,
    (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7,
    (((((x1.trans x2).trans x3).trans x4).trans x5).trans x6).trans x7⟩
  · constructor <;> simp [t,f,e,d,c,get_put]
  · simp [t,f,e,d,c,a,get_put,get_write,addr,BitVec.ofNat_add]

end GWBasic.Proofs.Text.Expression.Calls
