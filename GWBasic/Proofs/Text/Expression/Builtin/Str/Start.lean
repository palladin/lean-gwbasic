import GWBasic.Proofs.Text.Expression.Builtin.Str.Sign
import GWBasic.Proofs.Text.Expression.Reserve

/-! Allocate a string slot, save the size and sign, then start the byte loop with the two addresses. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}

open Temps (ptr start position plus)
open High (HasByte writeByte)
open Interactive.Entry.Reader (chars char_code)


abbrev writes : List XReg := [.X0,.X8,.X15,.X16,.X17,.X19,.X20,.X30]

theorem startCopy (h : At n textpc%L.stringDigits_8 s m)
    (small : n < 256) (short : bs.length ≤ 21) (source : bytesAt s 65408 bs)
    (len : s.get .X6 = .ofNat 64 bs.length) (neg : s.get .X23 = signWord v.negative) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t writes ∧ At (n+1) textpc%L.copyDigitsText t u ∧
      Copy t u.data n (prefixByte v) bs 0 ∧ t.get .X17 = .ofNat 64 n ∧ t.get .X15 = 1 ∧
      Kept n m.data u.data ∧
      Console.cycle .terminal (gas+21) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X20 (s.get .X6)
  let r := a.put .X19 65408
  have fr : Frame s r [.X20,.X19] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨m₁,h₁,k₁,e₁⟩ := h.step (textstep%L.stringDigits_8 s) (gas+20)
  obtain ⟨m₂,h₂,k₂,e₂⟩ := h₁.step (textstep%L.stringDigits_12 a) (gas+19)
  obtain ⟨q,m₃,fq,h₃,idx,pos,tag,_,k₃,e₃⟩ := Temps.call h₂ small
    (dst:=textpc%L.stringDigits_20) (textstep%L.stringDigits_16 r) (gas+8)
  have size : q.get .X20 = .ofNat 64 bs.length := by
    rw [fq.reg _ (by decide)];simp [a,get_put,len]
  let w := q.put .X0 (q.get .X20 + 1)
  have fw : Frame q w [.X0] := Frame.refl.put (by decide)
  have byte : CPU.byte (w.get .X0) = (bs.length+1).toUInt8 := by
    rw [get_put,ite_eq_left rfl,size,Entry.Packed.byte_nat]
    change (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 1).toNat.toUInt8 = _
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sign : w.get .X23 = signWord v.negative := by
    rw [fw.reg _ (by decide),fq.reg _ (by decide),fr.reg _ (by decide),neg]
  obtain ⟨m₄,h₄,k₄,e₄⟩ := h₃.step (textstep%L.stringDigits_20 q) (gas+7)
  obtain ⟨l,y,m₅,le,fy,h₅,init,k₅,e₅⟩ := header h₄ small short
    ((fw.reg _ (by decide)).trans pos) byte sign (gas+2)
  obtain ⟨g,rfl⟩ := splitGas l 2
  obtain ⟨m₆,h₆,k₆,e₆⟩ := h₅.step (textstep%L.positiveText_4 y) (g+1)
  let z := y.put .X16 (y.get .X16 + 2)
  obtain ⟨u,last,k,eq⟩ := h₆.step (textstep%L.positiveText_8 z) g
  let t := z.put .X8 0
  have ft : Frame q t [.X0,.X16,.X8] :=
    (((fw.trans fy).weaken (by decide)).put (by decide)).put (by decide)
  have all : Frame s t writes := (fr.weaken (by decide)).trans
    ((fq.weaken (by decide)).trans (ft.weaken (by decide)))
  refine ⟨g,t,u,by omega,all,last,⟨init.keep (k₆.trans k),source.same all.mem,?_,?_,?_,
    (ft.reg _ (by decide)).trans size⟩,(ft.reg _ (by decide)).trans idx,(ft.reg _ (by decide)).trans tag,
    (Kept.upper (k₁.trans k₂)).trans (k₃.trans ((Kept.upper k₄).trans (k₅.trans (.upper (k₆.trans k))))),
    e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans eq)))))⟩
  · rw [ft.reg _ (by decide),fq.reg _ (by decide)];simp [get_put]
  · simp [t,z,get_put,fy.reg .X16 (by decide),pos]
  · simp [t,get_put]

end GWBasic.Proofs.Text.Expression.Builtin.Str
