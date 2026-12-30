import GWBasic.Proofs.Text.Expression.Symbols.Load
import GWBasic.Proofs.Text.Expression.Symbols.Cell
import GWBasic.Proofs.Text.Expression.Reserve

/-! The copy loop moves a length-prefixed cell from its final byte back through the length byte. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Temps (ptr plus position)
open High (HasByte writeByte)
variable {x : String}


namespace Copy

abbrev data (x : String) := x.length.toUInt8 :: Variables.chars x

theorem length (x : String) : (data x).length = x.length+1 := by
  simp [data,Variables.chars,String.length_toList]

structure Filled (d : MachineData) (n : Nat) (x : String) (j : Nat) : Prop where
  small : n < 256
  short : x.length ≤ 255
  chars : ∀ c ∈ x.toList, c.toNat ≤ 255
  bytes : ∀ i (hi : i < (data x).length), j ≤ i → HasByte d (ptr n + .ofNat 64 i) (data x)[i]

theorem Filled.keep (h : Filled d n x j) (k : CPU.PreservesUpper d e) :
    Filled e n x j := by
  have := h.small
  have := h.short
  refine ⟨h.small,h.short,h.chars,?_⟩
  intro i hi le
  have := length x
  have a := plus h.small (j:=i) (by omega)
  unfold Temps.start at a
  exact (k.memory _ _ (by omega) (by omega)).trans (h.bytes i hi le)

theorem Filled.put (h : Filled d n x (j+1)) (hi : j < (data x).length) :
    Filled (writeByte d (ptr n + .ofNat 64 j) (data x)[j]) n x j := by
  have := h.small
  have := h.short
  have := length x
  have a := plus h.small (j:=j) (by omega)
  refine ⟨h.small,h.short,h.chars,?_⟩
  intro i lt le
  by_cases eq : i = j
  · subst i;exact High.getByte ..
  have b := plus h.small (j:=i) (by omega)
  unfold Temps.start at a b
  unfold HasByte
  rw [High.apart _ _ _ (by omega) (by omega)]
  exact h.bytes _ lt (by omega)

theorem Filled.result (h : Filled d n x 0) : StringAt d (.ofNat 64 n) x := by
  have := h.small
  refine ⟨by rw [BitVec.toNat_ofNat];omega,by have := h.short;omega,h.chars,?_,?_⟩
  · have first := h.bytes 0 (by rw [length];omega) (Nat.zero_le _)
    rw [show ptr n + BitVec.ofNat 64 0 = ptr n by simp] at first
    exact first
  · intro j lt
    exact h.bytes (j+1) (by rw [data,List.length_cons];omega) (Nat.zero_le _)

structure Span (s : CPU.State) (d : MachineData) (n i : Nat) (x : String) (j : Nat) : Prop where
  filled : Filled d n x (j+1)
  fit : i+256 ≤ 65536
  live : j < (data x).length
  bytes : bytesAt s i (data x)
  src : s.get .X19 = .ofNat 64 i
  dst : s.get .X16 = ptr n
  idx : s.get .X20 = .ofNat 64 j

end Copy

end GWBasic.Proofs.Text.Expression.Symbols
