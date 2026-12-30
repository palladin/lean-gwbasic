import GWBasic.Proofs.Text.HighBytes

/-! A statement allocates string slots in increasing order. The
counter and the fresh part of the array may change. The earlier
temporaries, guest bytes and the physical stack remain available. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

def start (n : Nat) := 73728 + n*256

def Count (d : MachineData) (n : Nat) := Mem.loadBytes d.dmem 65944 8 = some ((BitVec.ofNat 64 n).toBytes 8)

structure Area (d : MachineData) (n : Nat) : Prop where
  base : d.regs.X26 = 65536
  count : Count d n
  mapped : ∀ p : Word, 73728 ≤ p.toNat → p.toNat < 139264 → Mapped d p

structure Kept (n : Nat) (d e : MachineData) : Prop where
  stack : e.regs.SP = d.regs.SP
  base : e.regs.X26 = d.regs.X26
  memory : ∀ (p : Word) (k : Nat), 65536 ≤ p.toNat → p.toNat + k ≤ 262144 →
    (p.toNat + k ≤ 65944 ∨ 65952 ≤ p.toNat) →
    (p.toNat + k ≤ start n ∨ 139264 ≤ p.toNat) →
    Mem.loadBytes e.dmem p k = Mem.loadBytes d.dmem p k

theorem Kept.upper (h : CPU.PreservesUpper d e) : Kept n d e :=
  ⟨h.stack,h.base,fun p k lo hi _ _ => h.memory p k lo hi⟩

theorem Kept.trans (h : Kept n d e) (h' : Kept n e f) : Kept n d f :=
  ⟨h'.stack.trans h.stack,h'.base.trans h.base,
    fun p k lo hi cnt out => (h'.memory p k lo hi cnt out).trans (h.memory p k lo hi cnt out)⟩

theorem Kept.earlier (h : Kept n d e) (le : a ≤ n) : Kept a d e := by
  refine ⟨h.stack,h.base,?_⟩
  intro p k lo hi cnt out
  exact h.memory p k lo hi cnt (out.imp_left (fun le' => Nat.le_trans le' (by unfold start;omega)))

theorem Area.upper (h : Area d n) (k : CPU.PreservesUpper d e) : Area e n := by
  refine ⟨k.base.trans h.base,(k.memory _ _ (by decide) (by decide)).trans h.count,?_⟩
  intro p lo hi
  obtain ⟨v,read⟩ := h.mapped p lo hi
  exact ⟨v,(k.memory _ _ (by omega) (by omega)).trans read⟩

theorem Area.inc (h : Area d n) :
    Area (High.write d 65944 (.ofNat 64 (n+1))) (n+1) ∧
    Kept n d (High.write d 65944 (.ofNat 64 (n+1))) := by
  refine ⟨⟨h.base,High.read ..,fun p lo hi => High.single (h.mapped p lo hi) _ _⟩,
    rfl,rfl,?_⟩
  intro p k lo hi cnt _
  exact High.other _ _ _ (by decide) (by omega) cnt.symm

theorem Area.write (h : Area d a) (lo : start n ≤ p.toNat) (hi : p.toNat < 139264)
    (b : UInt8) : Area (writeByte d p b) a ∧ Kept n d (writeByte d p b) := by
  refine ⟨⟨h.base,?_,fun q l u => (h.mapped q l u).put p b⟩,rfl,rfl,?_⟩
  · exact (High.apart _ _ _ (by decide) (.inr (by change 65944 + 8 ≤ p.toNat;unfold start at lo;omega))).trans h.count
  · intro q k low high _ out
    exact High.apart _ _ _ (by omega) (by omega)

end GWBasic.Proofs.Text.Expression.Temps
