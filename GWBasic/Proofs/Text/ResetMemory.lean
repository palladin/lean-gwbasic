import GWBasic.Proofs.Text.Reset
import GWBasic.Proofs.Interactive.Memory

/-! Memory effects of a text-mode reset. POKEd memory and the screen
settings must survive a successful edit. -/

namespace GWBasic.Proofs.Text.Zero

open AArch64 Interactive
open Kraken.AArch64 (MachineData)

structure Changed (d e : MachineData) : Prop where
  stack : e.regs.SP = d.regs.SP
  base : e.regs.X26 = d.regs.X26
  empty : Empty e
  memory : ∀ (p : Word) (n : Nat), 65536 ≤ p.toNat → p.toNat + n ≤ 262144 →
    (p.toNat + n ≤ 65952 ∨ 65960 ≤ p.toNat) →
    (p.toNat + n ≤ 65976 ∨ 65984 ≤ p.toNat) →
    Mem.loadBytes e.dmem p n = Mem.loadBytes d.dmem p n

variable {d e f : MachineData}

theorem Changed.before (h : Changed e f) (k : CPU.PreservesUpper d e) : Changed d f :=
  ⟨h.stack.trans k.stack, h.base.trans k.base, h.empty, fun p n a b c g =>
    (h.memory p n a b c g).trans (k.memory p n a b)⟩

theorem Changed.after (h : Changed d e) (k : CPU.PreservesUpper e f) : Changed d f :=
  ⟨k.stack.trans h.stack, k.base.trans h.base, h.empty.keep k, fun p n a b c g =>
    (k.memory p n a b).trans (h.memory p n a b c g)⟩

private theorem low (d : MachineData) (p : Word) (h : p.toNat + 8 ≤ 65536) :
    CPU.PreservesUpper d (word d p) := by
  refine ⟨rfl, rfl, fun a n lo hi => apart d _ (by omega) (by omega) (.inl (by omega))⟩

theorem changed (d : MachineData) : Changed d (machine d) := by
  have ext : Changed d (word (word d 65952) 65976) := by
    refine ⟨rfl, rfl, ⟨?_, cleared _ _⟩, ?_⟩
    · rw [apart _ _ (by decide) (by decide) (by decide), cleared]
    · intro p n lo hi first last
      rw [apart (p := 65976) (q := p) _ n (by decide) (by omega) last.symm,
        apart (p := 65952) (q := p) _ n (by decide) (by omega) first.symm]
  have set : CPU.PreservesUpper (word (word d 65952) 65976)
      {word (word d 65952) 65976 with regs.X27 := 912} := ⟨rfl,rfl, fun _ _ _ _ => rfl⟩
  exact ext.after (set.trans ((low _ 912 (by decide)).trans ((low _ 920 (by decide)).trans
    ((low _ 928 (by decide)).trans (low _ 936 (by decide))))))

variable {s : CPU.State} {bs : List UInt8} {i : Nat}

theorem untouched (h : bytesAt s i bs) (bound : i + bs.length ≤ 65536)
    (p : Nat) (fits : p + 8 ≤ 262144) (apart : i + bs.length ≤ p ∨ p + 8 ≤ i) :
    bytesAt (mirror s (.ofNat 64 p)) i bs := by
  intro j hj
  rw [read_other _ (by rw [BitVec.toNat_ofNat]; omega) (by
    rw [small_mask (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega), h]

theorem outside (h : bytesAt s i bs) (bound : i + bs.length ≤ 65536)
    (apart : i + bs.length ≤ 912 ∨ 944 ≤ i) : bytesAt (cpu s) i bs := by
  have a := untouched (untouched h bound 65952 (by decide) (by omega)) bound 65976
    (by decide) (by omega)
  have b := a.same (t := (mirror (mirror s 65952) 65976).put .X27 912) rfl
  exact untouched (untouched (untouched (untouched b bound 912 (by decide) (by omega))
    bound 920 (by decide) (by omega)) bound 928 (by decide) (by omega)) bound 936
    (by decide) (by omega)

private theorem written (s : CPU.State) (i : Nat) (hi : i + 8 ≤ 65536) :
    bytesAt (mirror s (.ofNat 64 i)) i bytes := by
  intro j hj
  change j < 8 at hj
  have val := loadBytes_written s.mem bytes (.ofNat 64 i) j 1 (by change j+1 ≤ 8; omega) (by decide)
  have eq : (bytes.drop j).take 1 = [bytes[j]] := by
    rw [List.drop_eq_getElem_cons (by exact hj)]
    rfl
  rw [eq, ← BitVec.ofNat_add] at val
  rw [CPU.State.read, small_mask (by omega), mirror]
  simp only [(one _ _ _).mp val]
  rfl

abbrev defaults := bytes ++ bytes ++ bytes ++ bytes

theorem default_types (s : CPU.State) : bytesAt (cpu s) 912 defaults := by
  let t := (mirror (mirror s 65952) 65976).put .X27 912
  have a := written t 912 (by decide)
  have b := Interactive.bytesAt.append.mpr
    ⟨untouched a (by decide) 920 (by decide) (by decide), written _ 920 (by decide)⟩
  have c := Interactive.bytesAt.append.mpr
    ⟨untouched b (by decide) 928 (by decide) (by decide), written _ 928 (by decide)⟩
  exact Interactive.bytesAt.append.mpr
    ⟨untouched c (by decide) 936 (by decide) (by decide), written _ 936 (by decide)⟩

end GWBasic.Proofs.Text.Zero
