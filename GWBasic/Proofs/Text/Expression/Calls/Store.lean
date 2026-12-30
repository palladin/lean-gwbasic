import GWBasic.Proofs.Text.Expression.Calls.Adjust
import GWBasic.Proofs.Text.Expression.Calls.Pair

/-! Connect paired stores to one physical console instruction while preserving the previous frame and all disjoint slots. -/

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

open Kraken.AArch64 (Instr)


def stp (a b : XReg) (off : Nat) : Instr := ⟨.W64,.STP (reg a) (reg b) (atSP off)⟩

theorem store (h : At n pc s m) (sp : Space m.data p) (a b : XReg) (off : Nat)
    (bound : p+off+16 ≤ cap) (hi : cap ≤ 262144) (gas : Nat)
    (op : opcode pc = stp a b off := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) s u ∧ Space u.data p ∧ Preserved cap m.data u.data ∧
      Slot u.data (p+off) (s.get a) ∧ Slot u.data (p+off+8) (s.get b) ∧
      (∀ i v, i+8 ≤ 262144 → (i+8 ≤ p+off ∨ p+off+16 ≤ i) → Slot m.data i v → Slot u.data i v) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := storePair (off := off) sp (by omega) pc a b
  unfold stp at op
  have vars : CPU.val m.data = s.get := h.rep.state.data.values
  rw [←op,vars] at act
  let d := High.write m.data (addr (p+off)) (s.get a)
  have old := sp.lower
  have l : Preserved cap m.data d := Preserved.write _ (by omega) (by omega) hi
  have k := l.trans (Preserved.write (q := p+off+8) (s.get b) (by omega) (by omega) hi)
  have data : CPU.DataRep s d := High.data (h.rep.state.data.pc s.pc) _
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  have data' := High.data (p := addr (p+off+8)) data (s.get b)
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  refine ⟨_,⟨Zero.represents h.rep data' rfl next,k.area h.area⟩,(sp.write _ _).write _ _,k,
    ?_,High.read ..,?_,Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩
  · have slot : Slot d (p+off) (s.get a) := High.read ..
    exact slot.after (by omega) (by omega) _
  · intro i v u sep hv
    exact (hv.after (p := p+off) u (by omega) _).after u (by omega) _

end GWBasic.Proofs.Text.Expression.Calls
