import GWBasic.Proofs.Text.Expression.Calls.Store

/-! Clear the two index fields in a name lookup frame with one paired store. -/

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

def zeroes (off : Nat) : Instr := ⟨.W64,.STP (.low .XZR .W64) (.low .XZR .W64) (atSP off)⟩

theorem zeroPair (h : Space d p) (ok : p+off+16 ≤ 262144) (pc : Int64) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.STP (.low .XZR .W64) (.low .XZR .W64) (atSP off)⟩ =
      .ok ⟨pair d (p+off) (0 : Word) (0 : Word),pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.store i (w := .W64) ((0 : Word).take 64) (fun d' =>
      d'.store (i+8) (w := .W64) ((0 : Word).take 64) (fun e => .done ⟨e,pc+4⟩)))) = _
  rw [h.check]
  unfold i
  rw [h.offset (by omega),plus]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self]
  rw [High.store (h.word (by omega) (by omega))]
  exact High.store ((h.write (p+off) (0 : Word)).word (by omega) (by omega))
    (fun e => .done ⟨e,pc+4⟩)

theorem clearPair (h : At n pc s m) (sp : Space m.data p) (off : Nat)
    (bound : p+off+16 ≤ cap) (hi : cap ≤ 262144) (gas : Nat)
    (op : opcode pc = zeroes off := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) s u ∧ Space u.data p ∧ Preserved cap m.data u.data ∧
      Slot u.data (p+off) (0 : Word) ∧ Slot u.data (p+off+8) (0 : Word) ∧
      (∀ i v, i+8 ≤ 262144 → (i+8 ≤ p+off ∨ p+off+16 ≤ i) → Slot m.data i v → Slot u.data i v) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := zeroPair (off := off) sp (by omega) pc
  unfold zeroes at op
  rw [←op] at act
  let d := High.write m.data (addr (p+off)) (0 : Word)
  have old := sp.lower
  have l : Preserved cap m.data d := Preserved.write _ (by omega) (by omega) hi
  have k := l.trans (Preserved.write (q := p+off+8) (0 : Word) (by omega) (by omega) hi)
  have data : CPU.DataRep s d := High.data (h.rep.state.data.pc s.pc) _
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  have data' := High.data (p := addr (p+off+8)) data (0 : Word)
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  refine ⟨_,⟨Zero.represents h.rep data' rfl next,k.area h.area⟩,(sp.write _ _).write _ _,k,
    ?_,High.read ..,?_,Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩
  · have slot : Slot d (p+off) (0 : Word) := High.read ..
    exact slot.after (by omega) (by omega) _
  · intro i v u sep hv
    exact (hv.after (p := p+off) u (by omega) _).after u (by omega) _

end GWBasic.Proofs.Text.Expression.Calls
