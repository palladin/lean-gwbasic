import GWBasic.Proofs.Text.Expression.Builtin.Character
import GWBasic.Proofs.Text.Expression.LiteralBytes

/-! The repeat loop writes a string from the last position down to one, leaving the length byte intact. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineData)
open Statement (Fragment)
open Interactive.Entry.Flow (size)
open Control.Reference (keep)

variable {dst : Int64} {d : MachineData} {r : Fragment} {n : Nat} {k : Success} {st : Stack}

namespace Builtin

variable {f : Fn} {c : Context st dst f} {i : Word}

namespace Repeat

open Temps (ptr start position plus)
open High (HasByte writeByte)

variable {j count : Nat} {ch : Char} {e : MachineData}

structure Fill (d : MachineData) (n count j : Nat) (ch : Char) : Prop where
  small : n < 256
  short : count < 256
  remaining : j ≤ count
  len : HasByte d (ptr n) count.toUInt8
  data : ∀ i, i < count → j ≤ i →
    HasByte d (ptr n + .ofNat 64 (i+1)) ch.toNat.toUInt8

theorem Fill.keep (h : Fill d n count j ch) (k : CPU.PreservesUpper d e) :
    Fill e n count j ch := by
  have := h.small
  have p := position h.small
  have := h.short
  unfold Temps.start at p
  refine ⟨h.small,h.short,h.remaining,(k.memory _ _ (by omega) (by omega)).trans h.len,?_⟩
  intro i lt ge
  have q := plus h.small (j := i+1) (by omega)
  unfold Temps.start at q
  exact (k.memory _ _ (by omega) (by omega)).trans (h.data i lt ge)

theorem Fill.put (h : Fill d n count (j+1) ch) :
    Fill (writeByte d (ptr n + .ofNat 64 (j+1)) ch.toNat.toUInt8) n count j ch := by
  have := h.short
  have := h.remaining
  have p := position h.small
  have q := plus h.small (j := j+1) (by omega)
  refine ⟨h.small,h.short,by omega,?_,?_⟩
  · unfold HasByte
    rw [High.apart _ _ _ (by omega) (by omega)]
    exact h.len
  intro i lt ge
  rcases Nat.eq_or_lt_of_le ge with rfl|more
  · exact High.getByte ..
  have r := plus h.small (j := i+1) (by omega)
  unfold HasByte
  rw [High.apart _ _ _ (by omega) (by omega)]
  exact h.data i lt more

theorem Fill.result (h : Fill d n count 0 ch) (byte : ch.toNat ≤ 255) :
    StringAt d (.ofNat 64 n) (String.ofList (List.replicate count ch)) := by
  have := h.small
  refine ⟨by rw [BitVec.toNat_ofNat];omega,by simpa using h.short,?_,?_,?_⟩
  · intro c mem
    simp only [String.toList_ofList,List.mem_replicate] at mem
    exact mem.2.symm ▸ byte
  · simpa [address,ptr,HasByte] using h.len
  intro i lt
  have size : i < count := by simpa [Variables.chars] using lt
  simpa [Variables.chars,address,ptr,HasByte] using h.data i size (Nat.zero_le _)

end Repeat
end Builtin
end GWBasic.Proofs.Text.Expression
