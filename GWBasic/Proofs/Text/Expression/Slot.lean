import GWBasic.Proofs.Text.Expression.Pointer

/-! Temporary strings occupy the upper workspace starting at 73728.
The length byte and at most 255 characters stay in the same slot. -/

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

variable {i : Word} {str : String} {e : MachineData}

theorem address_eq (h : i.toNat < 256) : (address i).toNat = 73728 + i.toNat * 256 := by
  rw [address,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change (73728 + i.toNat*256 % 2^64) % 2^64 = _
  omega

theorem StringAt.keep (h : StringAt d i str) (upper : CPU.PreservesUpper d e) :
    StringAt e i str := by
  have p := address_eq h.slot
  have le := h.slot
  refine ⟨le,h.short,h.bytes,?_,?_⟩
  · rw [upper.memory _ _ (by omega) (by omega)]
    exact h.length
  · intro j bound
    have size : j < str.length := by simpa [Variables.chars,String.length_toList] using bound
    have := h.short
    rw [upper.memory _ _ (by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)
      (by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)]
    exact h.chars j bound

namespace Pointer

abbrev changes : List XReg := .X30 :: regs

theorem call {sp} (a : Active w env shadow loc lines pc s m sp)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.stringPointer
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t b, Frame s t [.X30] ∧ CPU.returnPC t .X30 = dst ∧
      Active w env shadow loc lines
        (if s.get .X15 == 1 then textpc%L.stringPointer_8 else textpc%L.typeMismatch) t b sp ∧
      CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  let v := s.put .X30 dst.toUInt64.toBitVec
  have link : Frame s v [.X30] := Frame.refl.put (by decide)
  obtain ⟨u,h,first,one⟩ := a.advance link bl (gas+2) plain
  obtain ⟨t,b,fr,last,second,two⟩ := check h gas
  rw [link.reg _ (by decide : XReg.X15 ∉ [XReg.X30])] at last
  refine ⟨t,b,link.trans (fr.weaken (by simp)),?_,last,first.trans second,one.trans two⟩
  rw [CPU.returnPC,fr.reg _ (by decide)]
  unfold v
  rw [get_put,ite_eq_left rfl]

theorem string {sp} (a : Active w env shadow loc lines pc s m sp)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.stringPointer
      (s.put .X30 dst.toUInt64.toBitVec))) (tag : s.get .X15 = 1)
    (slot : StringAt m.data (s.get .X17) str) (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t b, Frame s t changes ∧ Active w env shadow loc lines dst t b sp ∧
      t.get .X17 = address (s.get .X17) ∧ StringAt b.data (s.get .X17) str ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨v,u,link,lr,run,first,one⟩ := call a bl (gas+3) plain
  rw [tag,ite_eq_left (by decide)] at run
  obtain ⟨t,b,fr,last,ptr,second,two⟩ := compute run lr gas
  rw [link.reg _ (by decide)] at ptr
  exact ⟨t,b,(link.weaken (by decide)).trans (fr.weaken (by decide)),last,ptr,
    slot.keep (first.trans second),one.trans two⟩

end Pointer

end GWBasic.Proofs.Text.Expression
