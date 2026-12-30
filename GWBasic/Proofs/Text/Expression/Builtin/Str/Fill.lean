import GWBasic.Proofs.Text.Expression.Builtin.Str.Format
import GWBasic.Proofs.Interactive.Print.Width
import GWBasic.Proofs.Text.Expression.Bytes

/-! The first byte is the length, the second is a blank or a minus, and decimal digits follow in order. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}

open Temps (ptr start position plus)
open High (HasByte writeByte)
open Interactive.Entry.Reader (chars char_code)


def prefixByte (v : Value) : UInt8 := if v.negative then 45 else 32

theorem content (pr : Entry.Display.Printable (encoded v.magnitudeText)) :
    (v.text.dropEnd 1).copy = String.ofList (chars (prefixByte v :: encoded v.magnitudeText)) := by
  have eq : String.ofList (chars (encoded v.magnitudeText)) = v.magnitudeText := by
    apply String.toByteArray_inj.mp
    exact ByteArray.ext (Array.toList_inj.mp (Entry.Flow.Printing.asciiString pr))
  have digits := congrArg String.toList eq
  rw [String.toList_ofList] at digits
  apply String.toList_inj.mp
  rw [String.toList_copy_dropEnd,String.toList_ofList,Value.text]
  change _ = Char.ofNat (prefixByte v).toNat :: chars (encoded v.magnitudeText)
  rw [digits]
  cases neg : v.negative <;> simp [prefixByte,neg,String.toList_append]

structure Filled (d : MachineData) (n : Nat) (b : UInt8) (bs : List UInt8) (j : Nat) : Prop where
  small : n < 256
  short : bs.length ≤ 21
  len : HasByte d (ptr n) (bs.length+1).toUInt8
  sign : HasByte d (ptr n + 1) b
  data : ∀ i (hi : i < bs.length), i < j → HasByte d (ptr n + .ofNat 64 (i+2)) bs[i]

theorem Filled.keep (h : Filled d n b bs j) (k : CPU.PreservesUpper d e) :
    Filled e n b bs j := by
  have := h.small
  have p := position h.small
  have q := plus h.small (j:=1) (by decide)
  change (ptr n + 1).toNat = _ at q
  have := h.short
  unfold Temps.start at p q
  refine ⟨h.small,h.short,(k.memory _ _ (by omega) (by omega)).trans h.len,
    (k.memory _ _ (by omega) (by omega)).trans h.sign,?_⟩
  intro i lt hi
  have q := plus h.small (j := i+2) (by omega)
  unfold Temps.start at q
  exact (k.memory _ _ (by omega) (by omega)).trans (h.data i lt hi)

theorem Filled.put (h : Filled d n b bs j) (lt : j < bs.length) :
    Filled (writeByte d (ptr n + .ofNat 64 (j+2)) bs[j]) n b bs (j+1) := by
  have := h.short
  have p := position h.small
  have q := plus h.small (j := j+2) (by omega)
  have z := plus h.small (j := 1) (by decide)
  change (ptr n + 1).toNat = _ at z
  refine ⟨h.small,h.short,?_,?_,?_⟩
  · unfold HasByte
    rw [High.apart _ _ _ (by omega) (by omega)]
    exact h.len
  · unfold HasByte
    rw [High.apart _ _ _ (by omega) (by omega)]
    exact h.sign
  intro i hi le
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with rfl|less
  · exact High.getByte ..
  have r := plus h.small (j := i+2) (by omega)
  unfold HasByte
  rw [High.apart _ _ _ (by omega) (by omega)]
  exact h.data i hi less

theorem Filled.result (h : Filled d n b bs bs.length) :
    StringAt d (.ofNat 64 n) (String.ofList (chars (b :: bs))) := by
  have := h.small
  have := h.short
  have same : Variables.chars (String.ofList (chars (b :: bs))) = b :: bs := by
    simp [Variables.chars,chars,Function.comp_def,char_code]
  refine ⟨by rw [BitVec.toNat_ofNat];omega,by simp [chars];omega,?_,?_,?_⟩
  · intro c mem
    rw [String.toList_ofList,chars,List.mem_map] at mem
    obtain ⟨q,_,rfl⟩ := mem
    rw [char_code];have := q.toNat_lt;omega
  · simpa [chars,address,ptr,HasByte,UInt8.add_comm] using h.len
  rw [same]
  intro i lt
  cases i with
  | zero => exact h.sign
  | succ i => exact h.data i (by simpa using lt) (by simpa using lt)

end GWBasic.Proofs.Text.Expression.Builtin.Str
