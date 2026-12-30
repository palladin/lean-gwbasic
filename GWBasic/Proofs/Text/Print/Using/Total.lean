import GWBasic.Proofs.Text.Print.Using.Pieces

/-! Reserve a row using the total of both literal lengths and the numeric length. -/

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


theorem total (h : At n textpc%L.fieldOutput_4 s m) (r : Ready pat n str m.data)
    (len : s.get .X6 = .ofNat 64 str.length) (gas : Nat) :
    ∃ t u, Frame s t [.X0,.X6] ∧ At n textpc%L.fieldOutput_20 t u ∧
      t.get .X6 = .ofNat 64 (pat.item str).length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := Expression.Calls.one h r.stack .X0 8
    (r.read _ (.ofNat 64 pat.fmt.before.length) (by simp [Pattern.slots])) (gas+3)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.fieldOutput_8 _) (gas+2)
  have k := kb.trans kc
  obtain ⟨d,hd,kd,ed⟩ := Expression.Calls.one hc (r.stack.keep k) .X0 24
    ((r.toResident.keep k).read _ (.ofNat 64 pat.fmt.after.length) (by simp [Pattern.slots])) (gas+1)
  obtain ⟨u,last,ku,eu⟩ := hd.step (textstep%L.fieldOutput_16 _) gas
  refine ⟨_,u,?_,last,?_,k.trans (kd.trans ku),by rw [eb,ec,ed,eu]⟩
  · exact (((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide)
  · simp only [Pattern.item,String.length_append,get_put,ite_true,reduceCtorEq,ite_false,len,
      BitVec.shiftLeft_zero,BitVec.ofNat_add]
    rw [BitVec.add_comm (.ofNat 64 str.length)]

set_option maxRecDepth 4096 in
theorem display (h : At n textpc%L.fieldOutput_4 s m) (r : Ready pat n str m.data)
    (len : s.get .X6 = .ofNat 64 str.length) (cfg : Terminal.Width m.data cols)
    (pos : s.get .X13 = .ofNat 64 col) (bound : col ≤ 80) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t itemRegs ∧ At n textpc%L.fieldOutput_48 t u ∧
      t.get .X13 = .ofNat 64 (afterRow cols col (pat.item str).length) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+24527) (.running none m) = output (beforeRow cols col (pat.item str).length)
        (output (rendered (pat.item str).toList) (Console.cycle .terminal g (.running none u))) := by
  obtain ⟨a,b,fa,ha,size,kb,eb⟩ := total h r len (gas+24523)
  have small : (pat.item str).length ≤ 512 := by
    have := r.slot.short
    have := r.size
    have := pat.fits
    rw [Pattern.item,String.length_append,String.length_append]
    omega
  obtain ⟨j,c,d,lo,fc,hc,atCol,kd,ed⟩ := beginItem ha (cfg.keep kb)
    ((fa.reg _ (by decide)).trans pos) size bound small
    (dst:=textpc%L.fieldOutput_24) (textstep%L.fieldOutput_20 _) (gas+24495)
  obtain ⟨i,rfl⟩ := splitGas j 24495
  obtain ⟨g,t,u,low,ft,last,ku,eu⟩ := pieces hc ((r.keep h ha fa kb).keep ha hc fc kd) i
  exact ⟨g,t,u,by omega,(fa.weaken (by decide)).trans ((fc.weaken (by decide)).trans (ft.weaken (by decide))),
    last,(ft.reg _ (by decide)).trans atCol,kb.trans (kd.trans ku),by rw [eb,ed,eu]⟩

end GWBasic.Proofs.Text.Print.Using
