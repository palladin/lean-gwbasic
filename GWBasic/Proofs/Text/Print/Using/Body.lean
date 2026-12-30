import GWBasic.Proofs.Text.Print.Using.Iteration

/-! Initialize the field buffer at 64640, suppress a negative sign on rounded zero, then run the digit loop. -/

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


structure Render (s : CPU.State) (z places : Nat) (neg : Bool) : Prop extends Carry s z where
  sign : s.get .X23 = Entry.Packed.signWord neg
  decimal : s.get .X7 = .ofNat 64 places
  ten : s.get .X5 = 10

abbrev startRegs : List XReg := [.X8,.X19,.X3,.X23]

theorem beginBody (h : Render s z places neg) (base : s.get .X25 = 0#64) :
    ∃ t, Frame s t startRegs ∧ Path 6 textpc%L.renderField s textpc%L.fixedFieldDigit t ∧
      State t [] (neg && z != 0) places 0 ∧ Carry t z := by
  let a := (s.put .X8 64640).put .X8 64640
  let b := (a.put .X19 64640).put .X3 0
  have f : Frame s b startRegs := by unfold b a;keep_registers
  have path : Path 5 textpc%L.renderField s
      (if s.get .X17 != 0 then textpc%L.fixedFieldDigit else textpc%L.renderField_20) b := by
    have run := steps% L.renderField .. L.renderField_16 from s
    simpa [get_put,base,b,a] using run
  have ptr : b.get .X19 = .ofNat 64 (offset []) := by simp [b,a,get_put,offset]
  have endAt : b.get .X8 = 64640 := by simp [b,a,get_put]
  have count : b.get .X3 = 0 := by simp [b,get_put]
  by_cases zero : z = 0
  · rw [ite_eq_right (mt bne_iff_ne.mp (fun ne => ne (h.zero.mpr zero)))] at path
    let t := b.put .X23 0
    have fr : Frame s t startRegs := f.put (by decide)
    refine ⟨t,fr,path.add (.step (textstep%L.renderField_20 b)),⟨⟨bytesAt.nil,by simp⟩,?_,?_,?_,
      (fr.reg _ (by decide)).trans h.decimal,(fr.reg _ (by decide)).trans h.ten,?_⟩,h.toCarry.keep ?_⟩
    · simp [t,get_put,ptr]
    · simp [t,get_put,endAt]
    · simp [t,get_put,zero,Entry.Packed.signWord]
    · simp [t,get_put,count]
    · intro r hr;simp at hr;rcases hr with rfl|rfl <;> exact fr.reg _ (by decide)
  rw [ite_eq_left (bne_iff_ne.mpr (mt h.zero.mp zero))] at path
  refine ⟨b,f,path.extend (by decide),⟨⟨bytesAt.nil,by simp⟩,ptr,endAt,?_,
    (f.reg _ (by decide)).trans h.decimal,(f.reg _ (by decide)).trans h.ten,count⟩,h.toCarry.keep ?_⟩
  · simp [b,a,get_put,h.sign,bne_iff_ne.mpr zero]
  · intro r hr;simp at hr;rcases hr with rfl|rfl <;> exact f.reg _ (by decide)

theorem renderBody (h : At n textpc%L.renderField s m) (data : Render s z places neg)
    (small : z < 10^90) (short : places ≤ 24) (gas : Nat) :
    ∃ g t u i, gas ≤ g ∧ Safe s t ∧ At n textpc%L.fieldMore_8 t u ∧
      State t (body z places) (neg && z != 0) places i ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1553) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,path,state,carry⟩ := beginBody data h.rep.safe.base
  obtain ⟨j,b,le,hb,kb,eb⟩ := h.walk path (gas+1547)
  have entry : nextPC z 0 places = textpc%L.fixedFieldDigit := by simp [nextPC]
  rw [←entry] at hb
  obtain ⟨l,rfl⟩ := splitGas j (17*91)
  have fit : (remaining z 0 places).length ≤ 91 := by rw [start];exact bound small short
  obtain ⟨g,t,u,i,lo,ft,last,buf,ku,eu⟩ := loop hb state carry (by simp) short
    (by rw [List.append_nil];omega) 91 fit l
  rw [List.append_nil,start] at buf
  exact ⟨g,t,u,i,by omega,(Scratch.frame fr).trans ft,last,buf,kb.trans ku,eb.trans eu⟩

end GWBasic.Proofs.Text.Print.Using
