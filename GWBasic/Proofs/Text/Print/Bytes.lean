import GWBasic.Proofs.Text.Print.Character

/-! Print zero to 255 bytes and return to the saved caller without touching the source, workspace or stack. -/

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


theorem outputAppend {α : Type} (a b : List UInt8) (rest : Cycle α) :
    output (a ++ b) rest = output a (output b rest) := List.foldr_append

theorem displayLoop (h : At n (continueAt cs) s m)
    (buf : Buffer m.data (s.get .X17) cs) (len : s.get .X6 = .ofNat 64 cs.length)
    (short : cs.length < 256) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t displayRegs ∧ At n textpc%L.displayEnd t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+32*cs.length) (.running none m) = output (rendered cs)
        (Console.cycle .terminal g (.running none u)) := by
  induction cs generalizing s m gas with
  | nil =>
    refine ⟨gas,s,m,Nat.le_refl _,.refl,h,.refl _,?_⟩
    rw [show rendered [] = [] by decide +kernel,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact (show ∀ x : Cycle State, x = output [] x from fun _ => rfl) _
  | cons c cs ih =>
    rw [List.length_cons] at short len ⊢
    obtain ⟨l,a,b,le,fr,last,ptr,count,k,eq⟩ := character h buf len (by omega) (gas+32*cs.length)
    have tail : Buffer b.data (a.get .X17) cs := by
      rw [ptr]
      exact buf.tail.keep (h.rep.state.data.pc s.pc) (last.rep.state.data.pc a.pc) fr.mem k
    obtain ⟨j,rfl⟩ := splitGas l (32*cs.length)
    obtain ⟨g,t,u,low,ft,after,high,run⟩ := ih last tail count (by omega) j
    refine ⟨g,t,u,by omega,fr.trans ft,after,k.trans high,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc,eq,run,render_cons (buf.bytes c (by simp)),outputAppend]

abbrev byteRegs : List XReg := .X28 :: displayRegs

theorem displayBytes (h : At n textpc%L.displayBytes s m)
    (buf : Buffer m.data (s.get .X17) cs) (len : s.get .X6 = .ofNat 64 cs.length)
    (short : cs.length < 256) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t byteRegs ∧ At n (CPU.returnPC s .X30) t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+(32*cs.length+3)) (.running none m) = output (rendered cs)
        (Console.cycle .terminal g (.running none u)) := by
  let a := s.put .X28 (s.get .X30)
  have f : Frame s a byteRegs := Frame.refl.put (by decide)
  have path : exec 2 textpc%L.displayBytes s = exec 0 (continueAt cs) a := by
    rw [more (textstep%L.displayBytes _),more (textstep%L.displayBytes_4 _)]
    simp only [get_put,reduceCtorEq,ite_false,len,testLength short,continueAt]
    rfl
  obtain ⟨b,hb,kb,eb⟩ := h.path path (gas+1+32*cs.length)
  have ptr : a.get .X17 = s.get .X17 := by simp [a,get_put]
  have size : a.get .X6 = .ofNat 64 cs.length := by simp [a,get_put,len]
  have input : Buffer b.data (a.get .X17) cs := by
    rw [ptr]
    exact buf.keep (h.rep.state.data.pc s.pc) (hb.rep.state.data.pc a.pc) f.mem kb
  obtain ⟨l,t,c,le,fr,last,k,eq⟩ := displayLoop hb input size short (gas+1)
  have ret : CPU.returnPC t .X28 = CPU.returnPC s .X30 := by
    rw [CPU.returnPC,fr.reg _ (by decide),show a.get .X28 = s.get .X30 by simp [a,get_put]];rfl
  obtain ⟨g,rfl⟩ := splitGas l 1
  obtain ⟨u,ready,ku,eu⟩ := last.step (textstep%L.displayEnd _) g
  rw [ret] at ready
  refine ⟨g,t,u,by omega,f.trans (fr.weaken (by decide)),ready,kb.trans (k.trans ku),?_⟩
  rw [show gas+(32*cs.length+3) = gas+1+32*cs.length+2 by omega,eb,eq,eu]

end GWBasic.Proofs.Text.Print
