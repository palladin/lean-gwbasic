import GWBasic.Proofs.Text.Print.Using.Pad
import GWBasic.Proofs.Text.Expression.Calls.Load

/-! Read the saved field width from the USING frame. The resulting low-memory buffer is exactly the fixed field produced by the specification. -/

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


abbrev sp := 262080

theorem finish (h : At n textpc%L.fieldLength s m) (buf : TextAt s cs)
    (base : s.get .X8 = 64640) (room : cs.length < 128) (short : width ≤ 24)
    (stack : Space m.data sp) (slot : Slot m.data (sp+32) (.ofNat 64 width)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (aligned cs width) ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+149) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldLength _) (gas+148)
  rw [BitVec.shiftLeft_zero] at hb
  obtain ⟨d,hd,kd,ed⟩ := Expression.Calls.one hb (stack.keep kb) .X5 32
    (slot.keep (by decide) kb (by decide)) (gas+147)
  let a := (s.put .X6 (s.get .X8-s.get .X19)).put .X5 (.ofNat 64 width)
  have f : Frame s a [.X6,.X5] := (Frame.refl.put (by decide)).put (by decide)
  have size : Sized a cs := by
    refine ⟨⟨buf.toSuffix.same f.mem,(f.reg _ (by decide)).trans buf.ptr⟩,?_⟩
    rw [show a.get .X6 = s.get .X8 - s.get .X19 by simp [a,get_put],base,buf.ptr]
    change BitVec.ofNat 64 64640 - _ = _
    have eq : 64640 = cs.length + offset cs := by unfold offset;omega
    conv => lhs;lhs;rw [eq,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨g,t,u,le,ft,out,last,ku,eu⟩ := align hd size (width:=width) (by simp [get_put]) room short gas
  exact ⟨g,t,u,le,(Scratch.frame f).trans ft,out,last,kb.trans (kd.trans ku),by rw [eb,ed,eu]⟩

def withSign (neg : Bool) (z places : Nat) :=
  if neg && z != 0 then '-'::body z places else body z places

theorem spelling (v : Spec.Value) (places width : Nat) :
    (Spec.fixedField v places width).toList = aligned (withSign v.negative (amount v places) places) width := by
  have eq : (signed v.negative (amount v places) places).toList = withSign v.negative (amount v places) places := by
    unfold signed withSign body
    split <;> simp
  rw [field,pad,aligned,←eq,String.length_toList]
  split <;> simp

theorem renderField (h : At n textpc%L.renderField s m) (data : Render s (amount v places) places v.negative)
    (small : amount v places < 10^90) (short : places ≤ 24) (limit : width ≤ 24)
    (stack : Space m.data sp) (slot : Slot m.data (sp+32) (.ofNat 64 width)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ Sized t (Spec.fixedField v places width).toList ∧
      (Spec.fixedField v places width).length ≤ 93 ∧ At n textpc%L.fieldOutput t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1706) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have len := bound small short
  obtain ⟨j,a,b,i,lo,fa,hb,state,kb,eb⟩ := renderBody h data small short (gas+153)
  obtain ⟨l,rfl⟩ := splitGas j 4
  obtain ⟨p,c,d,le,fc,buf,base,hd,kd,ed⟩ := minus hb state (by omega) l
  obtain ⟨r,rfl⟩ := splitGas p 149
  have fit : (withSign v.negative (amount v places) places).length ≤ 92 := by
    unfold withSign;split
    · rw [List.length_cons];omega
    · omega
  have same := kb.trans kd
  obtain ⟨g,t,u,low,ft,size,last,ku,eu⟩ := finish (cs:=withSign v.negative (amount v places) places)
    hd buf base (by omega) limit (stack.keep same) (slot.keep (by decide) same (by decide)) r
  refine ⟨g,t,u,by omega,fa.trans (fc.trans ft),by rw [spelling];exact size,?_,last,same.trans ku,by rw [eb,ed,eu]⟩
  rw [←String.length_toList,spelling,aligned]
  split <;> simp only [List.length_cons,List.length_append,List.length_replicate] <;> omega

end GWBasic.Proofs.Text.Print.Using
