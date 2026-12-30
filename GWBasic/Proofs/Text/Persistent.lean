import GWBasic.Proofs.Text.Table

/-! Guest POKEs and the text terminal survive program editing.
The words for the stack, expression scratch, name table and segment
are accounted for separately. -/

namespace GWBasic.Proofs.Text

open AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)

def StableRange (p : Word) (n : Nat) : Prop :=
  65536 ≤ p.toNat ∧ p.toNat + n ≤ 262144 ∧
  (p.toNat + n ≤ 65936 ∨ 65952 ≤ p.toNat) ∧
  (p.toNat + n ≤ 65952 ∨ 65960 ≤ p.toNat) ∧
  (p.toNat + n ≤ 65976 ∨ 65984 ≤ p.toNat)

def Stable (d e : MachineData) :=
  ∀ p n, StableRange p n → Mem.loadBytes e.dmem p n = Mem.loadBytes d.dmem p n

variable {d e f : MachineData}

theorem Stable.trans (a : Stable d e) (b : Stable e f) : Stable d f :=
  fun p n h => (b p n h).trans (a p n h)

theorem Preserved.stable {v m w u} (k : Preserved v m w u) : Stable m.data u.data :=
  fun p n h => k.high p n h.1 h.2.1 (h.2.2.1.imp_right (fun ge => Nat.le_trans (by decide) ge))

theorem Stable.upper (k : CPU.PreservesUpper d e) : Stable d e :=
  fun p n h => k.memory p n h.1 h.2.1

theorem Zero.Changed.stable (k : Zero.Changed d e) : Stable d e :=
  fun p n h => k.memory p n h.1 h.2.1 h.2.2.2.1 h.2.2.2.2

def HasWord (d : MachineData) (p : Word) (n : Nat) :=
  Mem.loadBytes d.dmem p 8 = some ((BitVec.ofNat 64 n).toBytes 8)

theorem HasWord.boot (p : Word) (hi : p.toNat+8 ≤ 262144) :
    HasWord Console.workspace.data p 0 := by
  have h := loadBytes_written ∅ (List.replicate 262144 0) 0 p.toNat 8
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide)
  change Mem.loadBytes Console.workspace.data.dmem p 8 = some (List.replicate 8 0)
  simpa [-List.reduceReplicate, Console.workspace, List.drop_replicate, List.take_replicate,
    Nat.min_eq_left (show 8 ≤ 262144 - p.toNat by omega)] using h

theorem HasWord.keep {p n} (w : HasWord d p n) (k : Stable d e)
    (h : StableRange p 8) : HasWord e p n :=
  (k p 8 h).trans w

/-- Entries may be in different orders. An update replaces the byte
in its machine slot and moves the binding to the front in Lean. -/
structure Guest (bytes : List (Nat × UInt8)) (d : MachineData) : Prop where
  length : bytes.length ≤ 512
  unique : (bytes.map Prod.fst).Nodup
  count : HasWord d 66032 bytes.length
  slots : ∃ ordered, List.Perm bytes ordered ∧
    ∀ (i : Nat) (h : i < ordered.length), ordered[i].1 < 1048576 ∧
      Mem.loadBytes d.dmem (.ofNat 64 (139264 + 8*i)) 4 =
        some ((BitVec.ofNat 32 ordered[i].1).toBytes 4) ∧
      Mem.loadBytes d.dmem (.ofNat 64 (139264 + 8*i + 4)) 1 = some [ordered[i].2]

structure Persistent (env : Spec.Environment) (d : MachineData) : Prop where
  scratch : Zero.Mapped d 65944
  mapped : ∀ p, StableRange p 1 → ∃ b, Mem.loadBytes d.dmem p 1 = some [b]
  guest : Guest env.bytes d
  width : (env.width = 80 ∧ HasWord d 65960 0) ∨
    ((env.width = 40 ∨ env.width = 80) ∧ HasWord d 65960 env.width)
  bar : HasWord d 65968 (if env.keyBar then 0 else 1)

namespace Persistent

variable {env : Spec.Environment}

theorem boot : Persistent {} Console.workspace.data := by
  refine ⟨⟨_,HasWord.boot _ (by decide)⟩,fun p h => ⟨0, workspace_zero _ (by have := h.2.1; omega)⟩,
    ⟨by decide, .nil, HasWord.boot _ (by decide), ⟨[], .nil, ?_⟩⟩,
    .inl ⟨rfl, HasWord.boot _ (by decide)⟩, HasWord.boot _ (by decide)⟩
  intro i hi
  exact False.elim (Nat.not_lt_zero _ hi)

theorem keep (h : Persistent env d) (k : Stable d e)
    (mapped : Zero.Mapped e 65944) : Persistent env e := by
  have width : StableRange 65960 8 := by unfold StableRange; decide
  refine ⟨mapped,fun p range => ?_, ⟨h.guest.length, h.guest.unique,
    h.guest.count.keep k (by unfold StableRange; decide), ?_⟩,
    h.width.imp (fun a => ⟨a.1,a.2.keep k width⟩) (fun a => ⟨a.1,a.2.keep k width⟩),
    h.bar.keep k (by unfold StableRange; decide)⟩
  · rw [k _ _ range]
    exact h.mapped _ range
  · obtain ⟨xs, perm, slots⟩ := h.guest.slots
    refine ⟨xs,perm,fun i hi => ⟨(slots i hi).1,?_⟩⟩
    have le := h.guest.length
    rw [perm.length_eq] at le
    rw [k _ _ (by unfold StableRange; rw [BitVec.toNat_ofNat]; omega),
      k _ _ (by unfold StableRange; rw [BitVec.toNat_ofNat]; omega)]
    exact (slots i hi).2

theorem clear (h : Persistent env d) : Persistent env.clear d :=
  ⟨h.scratch, h.mapped, h.guest, h.width, h.bar⟩

end Persistent

end GWBasic.Proofs.Text
