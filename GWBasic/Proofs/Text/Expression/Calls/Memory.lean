import GWBasic.Proofs.Text.Expression.Top

/-! The physical call stack grows downwards. A callee can change its own slots while older frames and the BASIC workspace remain available. -/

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


def addr (p : Nat) : Word := .ofNat 64 p

structure Space (d : MachineData) (p : Nat) : Prop where
  pointer : d.regs.SP.toBitVec = addr p
  lower : 196608 ≤ p
  upper : p ≤ 262144
  aligned : p % 16 = 0
  mapped : ∀ i : Word, 196608 ≤ i.toNat → i.toNat < 262144 → High.Mapped d i

structure Preserved (cap : Nat) (d e : MachineData) : Prop where
  base : e.regs.X26 = d.regs.X26
  memory : ∀ (i : Word) (k : Nat), 65536 ≤ i.toNat → i.toNat+k ≤ 262144 →
    (i.toNat+k ≤ 196608 ∨ cap ≤ i.toNat) →
    Mem.loadBytes e.dmem i k = Mem.loadBytes d.dmem i k

def Slot (d : MachineData) (p : Nat) (v : Word) : Prop :=
  Mem.loadBytes d.dmem (addr p) 8 = some (v.toBytes 8)

theorem Preserved.fields (h : Preserved cap d e) : Caller.Fields d e :=
  fun i j lo hi => h.memory i j (by omega) (by omega) (.inl (by omega))

theorem Preserved.upper (h : CPU.PreservesUpper d e) : Preserved cap d e :=
  ⟨h.base,fun i k lo hi _ => h.memory i k lo hi⟩

theorem Preserved.trans (h : Preserved cap d e) (j : Preserved cap e f) : Preserved cap d f :=
  ⟨j.base.trans h.base,fun i k lo hi hh => (j.memory i k lo hi hh).trans (h.memory i k lo hi hh)⟩

theorem Preserved.area (h : Preserved cap d e) (before : Area d n) : Area e n := by
  refine ⟨h.base.trans before.base,(h.memory _ _ (by decide) (by decide) (.inl (by decide))).trans before.count,?_⟩
  intro i lo hi
  obtain ⟨v,hv⟩ := before.mapped i lo hi
  exact ⟨_,(h.memory i 1 (by omega) (by omega) (.inl (by omega))).trans hv⟩

theorem Space.live {w env shadow loc lines r' last st xs}
    (h : Top w env shadow r' loc lines last dst st n xs pc s m) : Space m.data st.sp := by
  have ht := h.stack.native
  refine ⟨by rw [h.active.here.stack];rfl,ht.lower,ht.upper,ht.aligned,?_⟩
  intro i lo hi
  exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)

theorem Space.keep (h : Space d p) (j : CPU.PreservesUpper d e) : Space e p := by
  refine ⟨by rw [j.stack,h.pointer],h.lower,h.upper,h.aligned,?_⟩
  intro i lo hi
  obtain ⟨v,hv⟩ := h.mapped i lo hi
  exact ⟨_,(j.memory i 1 (by omega) (by omega)).trans hv⟩

theorem Space.word (h : Space d p) (l : p ≤ q) (u : q+8 ≤ 262144) : Zero.Mapped d (addr q) := by
  apply Zero.mapped
  intro i hi
  have := h.lower
  apply h.mapped <;> simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem Slot.keep (h : Slot d q x) (hi : q+8 ≤ 262144) (j : CPU.PreservesUpper d e)
    (lo : 65536 ≤ q := by omega) : Slot e q x :=
  (j.memory _ _ (by simp only [addr,BitVec.toNat_ofNat];omega)
    (by simp only [addr,BitVec.toNat_ofNat];omega)).trans h

theorem Slot.after (h : Slot d q x) (hi : q+8 ≤ 262144) (away : p+8 ≤ q ∨ q+8 ≤ p)
    (y : Word) (lim : p+8 ≤ 262144 := by omega) : Slot (High.write d (addr p) y) q x := by
  unfold Slot
  rw [High.other] <;> first | exact h | simp only [addr,BitVec.toNat_ofNat]; omega

theorem Space.write (h : Space d p) (q : Nat) (x : Word) : Space (High.write d (addr q) x) p :=
  ⟨h.pointer,h.lower,h.upper,h.aligned,fun i lo hi => High.single (h.mapped i lo hi) _ _⟩

theorem Preserved.write (x : Word) (lo : 196608 ≤ q) (hi : q+8 ≤ cap) (bound : cap ≤ 262144) :
    Preserved cap d (High.write d (addr q) x) := by
  refine ⟨rfl,?_⟩
  intro i k a b c
  apply High.other <;> try simp only [addr,BitVec.toNat_ofNat]
  all_goals omega

end GWBasic.Proofs.Text.Expression.Calls
