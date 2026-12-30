import GWBasic.Proofs.Text.Print.Using.Chunk

/-! The three displays write the rendered prefix, field and suffix in order. The intervening calls leave the mask and numeric scratch bytes intact. -/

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


structure Ready (pat : Pattern) (n : Nat) (str : String) (d : MachineData) : Prop extends Resident pat n d where
  stack : Space d sp
  ptr : Slot d (sp+48) (.ofNat 64 (offset str.toList))
  len : Slot d (sp+56) (.ofNat 64 str.length)
  buf : Buffer d (.ofNat 64 (offset str.toList)) str.toList
  size : str.length ≤ 93

theorem Ready.keep (h : Ready pat n str m.data) (a : At n pc s m) (b : At n dst t u)
    (fr : Frame s t rs) (upper : CPU.PreservesUpper m.data u.data) : Ready pat n str u.data :=
  ⟨h.toResident.keep upper,h.stack.keep upper,h.ptr.keep (by decide) upper (by decide),
    h.len.keep (by decide) upper (by decide),h.buf.keep (a.rep.state.data.pc s.pc)
      (b.rep.state.data.pc t.pc) fr.mem upper,h.size⟩

def Pattern.item (pat : Pattern) (str : String) := pat.fmt.before ++ str ++ pat.fmt.after

set_option maxRecDepth 4096 in
theorem pieces (h : At n textpc%L.fieldOutput_24 s m) (r : Ready pat n str m.data) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n textpc%L.fieldOutput_48 t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+24495) (.running none m) = output (rendered (pat.item str).toList)
        (Console.cycle .terminal g (.running none u)) := by
  have fit := pat.fits
  have small := r.slot.short
  obtain ⟨j,a,b,lo,fa,ha,kb,eb⟩ := chunk h r.stack 0
    (r.read _ pat.base (by simp [Pattern.slots])) (r.read _ _ (by simp [Pattern.slots]))
    r.before (by omega) (dst:=textpc%L.fieldOutput_32) (fun a => textstep%L.fieldOutput_28 a) (gas+16330)
  have ra := r.keep h ha fa kb
  obtain ⟨i,rfl⟩ := splitGas j 16330
  obtain ⟨l,c,d,le,fc,hc,kd,ed⟩ := chunk ha ra.stack 48 ra.ptr ra.len ra.buf
    (by have := r.size;omega) (dst:=textpc%L.fieldOutput_40) (fun a => textstep%L.fieldOutput_36 a) (i+8165)
  have rc := ra.keep ha hc fc kd
  obtain ⟨k,rfl⟩ := splitGas l 8165
  obtain ⟨g,t,u,low,ft,last,ku,eu⟩ := chunk hc rc.stack 16
    (rc.read _ pat.suffix (by simp [Pattern.slots])) (rc.read _ _ (by simp [Pattern.slots]))
    rc.after (by omega) (dst:=textpc%L.fieldOutput_48) (fun a => textstep%L.fieldOutput_44 a) k
  refine ⟨g,t,u,by omega,fa.trans (fc.trans ft),last,kb.trans (kd.trans ku),?_⟩
  rw [eb,ed,eu,Pattern.item,String.toList_append,String.toList_append,renderAppend,renderAppend,
    outputAppend,outputAppend]

end GWBasic.Proofs.Text.Print.Using
