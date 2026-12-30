import GWBasic.Proofs.Text.Print.Using.Body

/-! The minus, overflow marker and padding all prepend a single literal byte to the buffer. -/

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


structure TextAt (s : CPU.State) (cs : List Char) : Prop extends Suffix s cs where
  ptr : s.get .X19 = .ofNat 64 (offset cs)

def prior (s : CPU.State) (c : Char) :=
  (s.put .X0 (CPU.widen c.toNat.toUInt8)).put .X19 (s.get .X19 - 1)

theorem prepend (h : At n pc s m) (buf : TextAt s cs)
    (room : cs.length < 128) (small : c.toNat ≤ 255)
    (path : Path 2 pc s dst (prior s c)) (gas : Nat)
    (ins : ImageIndex.opcode dst = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field 0 .X19)⟩ := by rfl)
    (bound : index dst < ImageIndex.codeSize := by decide +kernel)
    (valid : addressOK ImageIndex.codeSize (dst+4) := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ (∀ r ∉ [XReg.X0,.X19], t.get r = s.get r) ∧ TextAt t (c::cs) ∧
      At n (dst+4) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,b,lo,hb,kb,eb⟩ := h.walk path (gas+1)
  have f : Frame s (prior s c) [.X0,.X19] := (Frame.refl.put (by decide)).put (by decide)
  have ptr : (prior s c).get .X19 = .ofNat 64 (offset (c::cs)) := by
    simp [prior,get_put,buf.ptr]; exact dec room
  have val : CPU.byte ((prior s c).get .X0) = c.toNat.toUInt8 := by simp [prior,get_put,Entry.byte_widen]
  obtain ⟨g,rfl⟩ := splitGas j 1
  obtain ⟨t,u,ft,eq,last,hu,ku,eu⟩ := stored hb (buf.toSuffix.same f.mem) room ptr small val g ins bound valid
  exact ⟨g,t,u,by omega,(Scratch.frame f).trans ft,fun r hr => (eq r).trans (f.reg _ hr),
    ⟨last,(eq _).trans ptr⟩,hu,kb.trans ku,eb.trans eu⟩

theorem minus (h : At n textpc%L.fieldMore_8 s m)
    (state : State s cs neg places i) (room : cs.length < 128) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Safe s t ∧ TextAt t (if neg then '-'::cs else cs) ∧
      t.get .X8 = 64640 ∧ At n textpc%L.fieldLength t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := h.step (textstep%L.fieldMore_8 _) (gas+3)
  have buf : TextAt s cs := ⟨state.toSuffix,state.ptr⟩
  cases neg with
  | false =>
    rw [state.sign,ite_eq_left (by decide)] at hb
    exact ⟨gas+3,s,b,by omega,Scratch.refl,buf,state.base,hb,kb,eb⟩
  | true =>
    rw [state.sign,ite_eq_right (by decide)] at hb
    have path : Path 2 textpc%L.fieldMore_12 s textpc%L.fieldMore_20 (prior s '-') := by
      have p := steps% L.fieldMore_12 .. L.fieldMore_16 from s
      simp only [get_put,reduceCtorEq,ite_false] at p
      exact p
    obtain ⟨g,t,u,le,ft,eq,last,hu,ku,eu⟩ := prepend hb buf room (by decide) path gas
    exact ⟨g,t,u,le,ft,last,(eq _ (by decide)).trans state.base,hu,kb.trans ku,eb.trans eu⟩

end GWBasic.Proofs.Text.Print.Using
