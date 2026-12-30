import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Expression.Calls.Links

/-! Leaf helpers preserve the return address in a sixteen-byte stack frame, even when the nested helper itself needs stack space. -/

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


theorem Preserved.extend (h : Preserved p d e) (le : p ≤ cap) : Preserved cap d e := by
  refine ⟨h.base,?_⟩
  intro i k lo hi outside
  exact h.memory i k lo hi (by omega)

theorem Slot.through (h : Slot d p x) (hi : p + 8 ≤ 262144) (k : Preserved p d e)
    (lo : 65536 ≤ p := by omega) : Slot e p x := by
  unfold Slot
  rw [k.memory] <;> first | exact h | simp only [addr,BitVec.toNat_ofNat];omega

theorem saveLink (h : At n pc s m) (sp : Space m.data p)
    (lo : 196608 + 16 ≤ p) (gas : Nat)
    (dec : opcode pc = push 16 := by rfl)
    (st : opcode (pc+4) = str (.reg .X30) 0 := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (more : index (pc+4) < codeSize := by decide +kernel)
    (step : addressOK codeSize (pc+4) := by decide +kernel)
    (last : addressOK codeSize (pc+4+4) := by decide +kernel) :
    ∃ b, At n (pc+4+4) s b ∧ Space b.data (p-16) ∧ Preserved p m.data b.data ∧
      Slot b.data (p-16) (s.get .X30) ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have hi := sp.upper
  obtain ⟨a,ha,sa,ka,_,x⟩ := adjust (q := p-16) (cap := p) h sp (by omega) (by omega)
    (by have := sp.aligned;omega) (by rw [dec];exact sub sp (by omega) pc)
    (gas+1) bound step (by rw [dec];exact nofun)
  obtain ⟨b,hb,sb,kb,slot,_,y⟩ := saveWord ha sa (.reg .X30) 0 (by omega) hi gas st more last
  exact ⟨b,hb,sb,ka.trans kb,slot,x.trans y⟩

theorem restoreLink (h : At n pc s m) (sp : Space m.data p)
    (hi : p+16 ≤ 262144) (slot : Slot m.data p x) (valid : Link x) (gas : Nat)
    (ld : opcode pc = ldr .X30 0 := by rfl)
    (inc : opcode (pc+4) = pop 16 := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (more : index (pc+4) < codeSize := by decide +kernel)
    (step : addressOK codeSize (pc+4) := by decide +kernel)
    (last : addressOK codeSize (pc+4+4) := by decide +kernel) :
    ∃ b, At n (pc+4+4) (s.put .X30 x) b ∧ Space b.data (p+16) ∧ Preserved (p+16) m.data b.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨a,ha,ka,first⟩ := link h sp slot valid (gas+1) ld bound step
  have sa := sp.keep ka
  obtain ⟨b,hb,sb,kb,_,second⟩ := adjust (cap := p+16) ha sa (by have := sa.lower;omega) hi
    (by have := sa.aligned;omega) (by rw [inc];exact add sa 16 _) gas more last (by rw [inc];exact nofun)
  exact ⟨b,hb,sb,(Preserved.upper ka).trans kb,first.trans second⟩

end GWBasic.Proofs.Text.Expression.Calls
