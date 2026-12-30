import GWBasic.Proofs.Text.Print.Draw
import GWBasic.Proofs.Text.Expression.Slot
import GWBasic.Proofs.Text.Expression.Path
import GWBasic.Proofs.Text.Operand

/-! The same display loop reads temporary strings above 64 KiB and formatted numbers in the low workspace. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}


structure Buffer (d : MachineData) (p : Word) (cs : List Char) : Prop where
  bytes : ∀ c ∈ cs, c.toNat ≤ 255
  data : ∀ j (h : j < cs.length), (p + BitVec.ofNat 64 j).toNat < 262144 ∧
    HasByte d (p + .ofNat 64 j) cs[j].toNat.toUInt8

theorem Buffer.keep (h : Buffer d p cs) (a : CPU.DataRep s d) (z : CPU.DataRep t e)
    (mem : t.mem = s.mem) (upper : CPU.PreservesUpper d e) : Buffer e p cs := by
  refine ⟨h.bytes,?_⟩
  intro j hj
  obtain ⟨bound,byte⟩ := h.data j hj
  refine ⟨bound,?_⟩
  unfold HasByte at *
  by_cases lo : (p + BitVec.ofNat 64 j).toNat < 65536
  · rw [z.mem _ lo,mem,←a.mem _ lo]
    exact byte
  rw [upper.memory _ _ (by omega) (by omega)]
  exact byte

theorem Buffer.head (h : Buffer d p (c::cs)) : HasByte d p c.toNat.toUInt8 := by
  have read : HasByte d (p + BitVec.ofNat 64 0) c.toNat.toUInt8 := (h.data 0 (by simp)).2
  simpa using read

theorem Buffer.tail (h : Buffer d p (c::cs)) : Buffer d (p+1) cs := by
  refine ⟨fun a mem => h.bytes a (by simp [mem]),?_⟩
  intro j hj
  rw [BitVec.add_assoc,show 1 + BitVec.ofNat 64 j = .ofNat 64 (j+1) by rw [BitVec.ofNat_add,BitVec.add_comm];rfl]
  exact h.data (j+1) (by simpa using hj)

theorem buffer (slot : Expression.StringAt d p x) : Buffer d (Expression.address p + 1) x.toList := by
  refine ⟨slot.bytes,?_⟩
  intro j hj
  rw [BitVec.add_assoc,show 1 + BitVec.ofNat 64 j = .ofNat 64 (j+1) by rw [BitVec.ofNat_add,BitVec.add_comm];rfl]
  have atJ := slot.chars j (by simpa [Variables.chars] using hj)
  have := Expression.address_eq slot.slot
  have := slot.slot
  have := slot.short
  rw [String.length_toList] at hj
  refine ⟨by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega,?_⟩
  simpa [Variables.chars] using atJ

def rendered (cs : List Char) := encoded (String.ofList (cs.map displayChar))

theorem render_cons (small : c.toNat ≤ 255) :
    rendered (c::cs) = glyph c.toNat.toUInt8.toNat ++ rendered cs := by
  have code : c.toNat.toUInt8.toNat = c.toNat := Nat.mod_eq_of_lt (by omega : c.toNat < 256)
  rw [rendered,List.map_cons,String.ofList_cons,Entry.encoded_append,glyph,code,Char.ofNat_toNat]
  rfl

end GWBasic.Proofs.Text.Print
