import GWBasic.Proofs.Text.Expression.Calls.Store

/-! Single-word saves on the aligned hardware stack, including the zero register. -/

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


open Kraken.AArch64 (Instr XRegOrXzr)

def value (s : CPU.State) : XRegOrXzr → Word
  | .reg a => s.get a
  | .XZR => 0

def str (a : XRegOrXzr) (off : Nat) : Instr := ⟨.W64,.STR (.low a .W64) (atSP off)⟩

theorem storeOne (sp : Space d p) (ok : p+off+8 ≤ 262144) (pc : Int64) (a : XRegOrXzr)
    (data : CPU.DataRep s d) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ (str a off) =
      .ok ⟨High.write d (addr (p+off)) (value s a),pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  have run (v : Word) : Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
      d.store i (w := .W64) (v.take 64) (fun u => .done ⟨u,pc+4⟩))) =
      .ok ⟨High.write d (addr (p+off)) v,pc+4⟩ := by
    rw [sp.check]
    unfold i
    rw [sp.offset (by omega)]
    simp only [BitVec.take, BitVec.extractLsb'_eq_self]
    exact High.store (sp.word (by omega) (by omega)) (fun e => .done ⟨e,pc+4⟩)
  cases a with
  | reg r =>
    rw [value,←data.values]
    exact run (CPU.val d r)
  | XZR => exact run 0

theorem saveWord (h : At n pc s m) (sp : Space m.data p) (a : XRegOrXzr) (off : Nat)
    (bound : p+off+8 ≤ cap) (hi : cap ≤ 262144) (gas : Nat)
    (op : opcode pc = str a off := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) s u ∧ Space u.data p ∧ Preserved cap m.data u.data ∧
      Slot u.data (p+off) (value s a) ∧
      (∀ i v, i+8 ≤ 262144 → (i+8 ≤ p+off ∨ p+off+8 ≤ i) → Slot m.data i v → Slot u.data i v) ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have act := storeOne (off := off) sp (by omega) pc a data
  rw [←op] at act
  have old := sp.lower
  have k := Preserved.write (d := m.data) (q := p+off) (value s a) (by omega) bound hi
  have data' := High.data (p := addr (p+off)) data (value s a)
    (by simp only [addr,BitVec.toNat_ofNat];omega) (by simp only [addr,BitVec.toNat_ofNat];omega)
  exact ⟨_,⟨Zero.represents h.rep data' rfl next,k.area h.area⟩,sp.write _ _,k,
    High.read ..,fun _ _ up sep hv => hv.after up sep.symm _,
    Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩

end GWBasic.Proofs.Text.Expression.Calls
