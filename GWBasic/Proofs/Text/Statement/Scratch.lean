import GWBasic.Proofs.Text.Saved

/-! Entering a statement resets the temporary string area. Repeated
empty statements reset the same word. All other storage survives. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (located Frame)
open Kraken.AArch64 (MachineData MachineState)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Reset (d e : MachineData) : Prop where
  stack : e.regs.SP = d.regs.SP
  base : e.regs.X26 = d.regs.X26
  empty : Mem.loadBytes e.dmem 65944 8 = some Zero.bytes
  memory : ∀ (p : Word) (n : Nat), 65536 ≤ p.toNat → p.toNat + n ≤ 262144 →
    (p.toNat + n ≤ 65944 ∨ 65952 ≤ p.toNat) →
    Mem.loadBytes e.dmem p n = Mem.loadBytes d.dmem p n

variable {d e f : MachineData} {s t : CPU.State} {u v : MachineState}

theorem Reset.after (h : Reset d e) (k : CPU.PreservesUpper e f) : Reset d f :=
  ⟨k.stack.trans h.stack, k.base.trans h.base,
    (k.memory _ _ (by decide) (by decide)).trans h.empty,
    fun p n a b c => (k.memory p n a b).trans (h.memory p n a b c)⟩

theorem Reset.trans (h : Reset d e) (k : Reset e f) : Reset d f :=
  ⟨k.stack.trans h.stack, k.base.trans h.base, k.empty,
    fun p n a b c => (k.memory p n a b c).trans (h.memory p n a b c)⟩

theorem Reset.stable (h : Reset d e) : Stable d e :=
  fun p n k => h.memory p n k.1 k.2.1 (k.2.2.1.imp_left (fun le => Nat.le_trans le (by decide)))

theorem Reset.saved {w packed env} (h : Reset u.data v.data) (before : Saved w env packed s u)
    (mem : t.mem = s.mem) : Saved w env packed t v := by
  refine ⟨before.table, before.cells, before.fits,
    before.persistent.keep h.stable ⟨_,h.empty⟩,
    before.variables.keep ?_ (h.memory _ _ (by decide) (by decide) (by decide))
      (h.memory _ _ (by decide) (by decide) (by decide))⟩
  intro i _ _
  rw [CPU.State.read, mem]; rfl

private theorem clear (base : d.regs.X26 = 65536) (h : Zero.Mapped d 65944) :
    Machine.cpu code.labels ⟨d,textpc%L.statement⟩ (opcode textpc%L.statement) =
      .ok ⟨Zero.word d 65944, textpc%L.statement_4⟩ := by
  change Kraken.Effects.run 0
    (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 408)) (w := .W64) (0 : Word)
      (fun v => .done ⟨v,textpc%L.statement_4⟩)) = _
  rw [base]
  exact Zero.store h (fun v => .done ⟨v,textpc%L.statement_4⟩)

theorem scratch (rep : Block.Represents (located textpc%L.statement s) u)
    (base : u.data.regs.X26 = 65536) (slot : Zero.Mapped u.data 65944) (gas : Nat) :
    ∃ v, Block.Represents (located textpc%L.statement_4 s) v ∧ Reset u.data v.data ∧
      Console.cycle .terminal (gas+1) (.running none u) =
      Console.cycle .terminal gas (.running none v) := by
  have data : CPU.DataRep s u.data := rep.state.data.pc s.pc
  have after : CPU.DataRep s (Zero.word u.data 65944) := by
    refine ⟨data.vars, fun p lo => ?_, data.equal, data.ge, data.signedLT⟩
    rw [Zero.apart _ _ (by decide) (by omega) (.inr (by change p.toNat + 1 ≤ 65944; omega))]
    exact data.mem p lo
  refine ⟨_,Zero.represents (dst := textpc%L.statement_4) rep after rfl,
    ⟨rfl,rfl,Zero.cleared _ _,?_⟩, Zero.internal gas rep (clear base slot)⟩
  intro p n lo hi ne
  exact Zero.apart _ _ (by decide) (by omega) ne.symm

end GWBasic.Proofs.Text.Statement
