import GWBasic.Proofs.Text.Print.Using.Extract

/-! Write one decimal digit directly into the scratch area and advance the digit count. The byte cursor also moves for a decimal point. -/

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


structure State (s : CPU.State) (cs : List Char) (neg : Bool) (places i : Nat) : Prop extends Suffix s cs where
  ptr : s.get .X19 = .ofNat 64 (offset cs)
  base : s.get .X8 = 64640
  sign : s.get .X23 = Entry.Packed.signWord neg
  decimal : s.get .X7 = .ofNat 64 places
  ten : s.get .X5 = 10
  count : s.get .X3 = .ofNat 64 i

theorem State.keep (h : State s cs neg places i) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X19,.X8,.X23,.X7,.X5,.X3], r ∉ rs := by decide) :
    State t cs neg places i :=
  ⟨h.toSuffix.same fr.mem,(fr.reg _ (keep _ (by decide))).trans h.ptr,
    (fr.reg _ (keep _ (by decide))).trans h.base,(fr.reg _ (keep _ (by decide))).trans h.sign,
    (fr.reg _ (keep _ (by decide))).trans h.decimal,(fr.reg _ (keep _ (by decide))).trans h.ten,
    (fr.reg _ (keep _ (by decide))).trans h.count⟩

private theorem ascii (h : i < 10) :
    CPU.byte (BitVec.ofNat 64 i + 48) = i.digitChar.toNat.toUInt8 ∧ i.digitChar.toNat ≤ 255 := by
  have all : ∀ k : Fin 10, CPU.byte (BitVec.ofNat 64 k.val + 48) = k.val.digitChar.toNat.toUInt8 ∧
      k.val.digitChar.toNat ≤ 255 := by decide +kernel
  exact all ⟨_,h⟩

theorem putDigit (h : At n textpc%L.fixedFieldDigit s m) (state : State s cs neg places i)
    (value : Carry s z) (room : cs.length < 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ At n textpc%L.fieldPut_16 t u ∧
      State t ((z%10).digitChar::cs) neg places (i+1) ∧ Carry t (z/10) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fr,step,digit,left⟩ := extract value state.ten
  have path := step.add (steps% L.fieldPut .. L.fieldPut_4 from a)
  let r := a.put .X19 (a.get .X19-1)
  let b := r.put .X0 (r.get .X0+48)
  have f : Frame a b [.X19,.X0] := (Frame.refl.put (by decide)).put (by decide)
  have keep := state.keep fr
  have ptr : b.get .X19 = .ofNat 64 (offset ((z%10).digitChar::cs)) := by
    simp [b,r,get_put,keep.ptr]
    exact dec room
  obtain ⟨byte,small⟩ := ascii (Nat.mod_lt z (by decide : 0 < 10))
  have val : CPU.byte (b.get .X0) = (z%10).digitChar.toNat.toUInt8 := by
    rw [show b.get .X0 = a.get .X0+48 by simp [b,r,get_put],digit,byte]
  obtain ⟨j,d,low,hd,kd,ed⟩ := h.walk path (gas+2)
  obtain ⟨g,rfl⟩ := splitGas j 2
  obtain ⟨y,e,fy,eq,buf,he,ke,ee⟩ := stored hd (keep.toSuffix.same f.mem) room ptr small val (g+1)
  obtain ⟨u,last,ku,eu⟩ := he.step (textstep%L.fieldPut_12 _) g
  let t := y.put .X3 (y.get .X3+1)
  have ft : Frame y t [.X3] := Frame.refl.put (by decide)
  refine ⟨g,t,u,by omega,(Scratch.frame fr).trans ((Scratch.frame f).trans (fy.trans (Scratch.frame ft))),
    last,⟨buf.same ft.mem,?_,?_,?_,?_,?_,?_⟩,left.keep ?_,kd.trans (ke.trans ku),by rw [ed,ee,eu]⟩
  · rw [ft.reg _ (by decide),eq];exact ptr
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.base]
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.sign]
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.decimal]
  · rw [ft.reg _ (by decide),eq,f.reg _ (by decide),keep.ten]
  · simp [t,get_put,eq,keep.count,BitVec.ofNat_add]
  · intro reg mem
    simp at mem
    rcases mem with rfl|rfl <;> rw [ft.reg _ (by decide),eq,f.reg _ (by decide)]

end GWBasic.Proofs.Text.Print.Using
