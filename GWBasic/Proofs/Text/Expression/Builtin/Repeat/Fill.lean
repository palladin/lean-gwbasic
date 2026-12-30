import GWBasic.Proofs.Text.Expression.Builtin.Character
import GWBasic.Proofs.Text.Expression.LiteralBytes

/-! The repeat loop writes a string from the last position down to one, leaving the length byte intact. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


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
