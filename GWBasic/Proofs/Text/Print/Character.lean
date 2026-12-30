import GWBasic.Proofs.Text.Print.Buffer

/-! One display iteration loads a byte, writes its complete glyph, then advances the pointer and the remaining BASIC length exactly once. -/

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


verify_text L.displayNext .. L.displayEnd
verify_text L.displayBytes .. L.displayBytes_4

abbrev displayRegs : List XReg := [.X0,.X30,.X17,.X6]

def continueAt (cs : List Char) : Int64 :=
  if cs = [] then textpc%L.displayEnd else textpc%L.displayByte

theorem testLength (short : cs.length < 256) :
    (BitVec.ofNat 64 cs.length == 0) = true ↔ cs = [] := by
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact List.length_eq_zero_iff

theorem displayNext (h : At n textpc%L.displayNext s m)
    (len : s.get .X6 = .ofNat 64 (cs.length+1)) (short : cs.length < 256)
    (gas : Nat) :
    ∃ t u, Frame s t displayRegs ∧ At n (continueAt cs) t u ∧
      t.get .X17 = s.get .X17 + 1 ∧ t.get .X6 = .ofNat 64 cs.length ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := (s.put .X17 (s.get .X17+1)).put .X6 (s.get .X6-1)
  have size : t.get .X6 = .ofNat 64 cs.length := by
    simp [t,get_put,len,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have fr : Frame s t displayRegs := (Frame.refl.put (by decide)).put (by decide)
  have path : exec 3 textpc%L.displayNext s = exec 0 (continueAt cs) t := by
    rw [more (textstep%L.displayNext _),more (textstep%L.displayNext_4 _),more (textstep%L.displayNext_8 _)]
    rw [show (s.put .X17 (s.get .X17+1)).get .X6 = s.get .X6 by simp [get_put]]
    change exec 0 (if t.get .X6 != 0 then textpc%L.displayByte else textpc%L.displayEnd) t = _
    have test : (t.get .X6 != 0) = true ↔ cs ≠ [] := by
      rw [size,bne_iff_ne];exact not_congr (beq_iff_eq.symm.trans (testLength short))
    simp only [test,ne_eq,ite_not,continueAt]
  obtain ⟨u,last,k,eq⟩ := h.path path gas
  exact ⟨t,u,fr,last,by simp [t,get_put],size,k,eq⟩

theorem character (h : At n textpc%L.displayByte s m)
    (buf : Buffer m.data (s.get .X17) (c::cs)) (len : s.get .X6 = .ofNat 64 (cs.length+1))
    (short : cs.length < 256) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t displayRegs ∧ At n (continueAt cs) t u ∧
      t.get .X17 = s.get .X17 + 1 ∧ t.get .X6 = .ofNat 64 cs.length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+32) (.running none m) = output (glyph c.toNat.toUInt8.toNat)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X0 (CPU.widen c.toNat.toUInt8)
  have read : HasByte m.data (CPU.val m.data .X17) c.toNat.toUInt8 := by
    rw [h.rep.state.data.values];exact buf.head
  obtain ⟨b,hb,kb,eb⟩ := h.assign (r:=.X0) (dst:=textpc%L.displayByte_4)
    (Block.byteLoad _ .X17 read) (gas+31)
  obtain ⟨i,t,le,fr,path⟩ := draw (s:=a) (b:=c.toNat.toUInt8) (by simp [a,get_put])
  obtain ⟨g,rfl'⟩ := splitGas 28 i
  obtain ⟨d,hd,kd,ed⟩ := emitted hb.rep path (gas+g+3)
  have atNext : At n textpc%L.displayNext t d := ⟨hd,hb.area.upper kd⟩
  have ft : Frame s t displayRegs := (Frame.refl.put (by decide)).trans (fr.weaken (by decide))
  obtain ⟨z,u,fz,last,ptr,count,k,eq⟩ :=
    displayNext atNext ((fr.reg _ (by decide)).trans (by simpa [a,get_put] using len)) short (gas+g)
  rw [fr.reg _ (by decide),show a.get .X17 = s.get .X17 by simp [a,get_put]] at ptr
  refine ⟨gas+g,z,u,Nat.le_add_right _ _,ft.trans fz,last,ptr,count,kb.trans (kd.trans k),?_⟩
  rw [show gas+32 = gas+31+1 by omega,eb,show gas+31 = gas+g+3+i by omega,ed,eq]

end GWBasic.Proofs.Text.Print
