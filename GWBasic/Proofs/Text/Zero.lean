import GWBasic.Proofs.Text.Bridge

/-! A word or pair store uses the full address space of the text
interpreter. Mirror its bytes in the logical CPU without truncating the
address. The scanner continues to see only the low 64 KiB. -/

namespace GWBasic.Proofs.Text.Zero

open AArch64
open Kraken.AArch64 (MachineData MachineState)
open Std.ExtHashMap

def bytes := (0 : Word).toBytes 8
def word (d : MachineData) (p : Word) : MachineData :=
  {d with dmem := Mem.storeBytes d.dmem p bytes}
def mirror (s : CPU.State) (p : Word) : CPU.State :=
  {s with mem := Mem.storeBytes s.mem p bytes}

def Mapped (d : MachineData) (p : Word) : Prop :=
  ∃ bs, Mem.loadBytes d.dmem p 8 = some bs

variable {s : CPU.State} {d : MachineData} {p q : Word}

theorem one (m : DataMem) (a : Word) (b : UInt8) :
    Mem.loadBytes m a 1 = some [b] ↔ m[a]? = some b := by
  simp only [Mem.loadBytes, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
    BitVec.add_zero, get?_eq_getElem?]
  cases m[a]? <;> simp

theorem data (h : CPU.DataRep s d) (p : Word) : CPU.DataRep (mirror s p) (word d p) := by
  refine ⟨h.vars, ?_, h.equal, h.ge, h.signedLT⟩
  intro a small
  have before := (one _ _ _).mp (h.mem a small)
  rw [one]
  simp only [word, mirror, Mem.storeBytes, union_eq, getElem?_union, before]
  cases (bytes.At p)[a]? <;> rfl

theorem mapped (p : Word)
    (h : ∀ i : Nat, i < 8 → ∃ b, Mem.loadBytes d.dmem (p + .ofNat 64 i) 1 = some [b]) :
    Mapped d p := by
  let bs := (List.range 8).map (fun i => d.dmem[p + .ofNat 64 i]?.getD 0)
  have read : (List.range 8).map (fun i => d.dmem.get? (p + .ofNat 64 i)) = bs.map some := by
    unfold bs
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨b, found⟩ := h i (List.mem_range.mp hi)
    simp only [Function.comp, get?_eq_getElem?, (one _ _ _).mp found]
    rfl
  refine ⟨bs, ?_⟩
  rw [Mem.loadBytes, read, List.mapM_map]
  simpa using List.mapM_pure (m := Option) (l := bs) (f := id)

theorem low_mapped (rep : CPU.DataRep s d) (p : Word) (bound : p.toNat + 8 ≤ 65536) :
    Mapped d p := by
  apply mapped
  intro i hi
  refine ⟨_, rep.mem _ ?_⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem apart (d : MachineData) (n : Nat) (bounded : p.toNat + 8 ≤ 2^64)
    (within : q.toNat + n ≤ 2^64) (other : p.toNat + 8 ≤ q.toNat ∨ q.toNat + n ≤ p.toNat) :
    Mem.loadBytes (word d p).dmem q n = Mem.loadBytes d.dmem q n :=
  loadBytes_disjoint d.dmem p q bytes n bounded within other

theorem read_other (s : CPU.State) (bounded : p.toNat + 8 ≤ 2^64)
    (other : p.toNat + 8 ≤ (mask q).toNat ∨ (mask q).toNat < p.toNat) :
    (mirror s p).read q = s.read q := by
  have h : mask q ∉ bytes.At p := by
    rw [mem_At_iff]
    rintro ⟨i, hi, eq⟩
    change i < 8 at hi
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat] at other
    omega
  simp only [mirror, CPU.State.read, Mem.storeBytes, union_eq, getElem?_union, getElem?_eq_none h]
  rfl

theorem cleared (d : MachineData) (p : Word) :
    Mem.loadBytes (word d p).dmem p 8 = some bytes := by
  have h := loadBytes_written d.dmem bytes p 0 8 (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h
  exact h

end GWBasic.Proofs.Text.Zero
