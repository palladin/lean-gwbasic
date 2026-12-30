import GWBasic.Proofs.Text.Guest.Store
import GWBasic.Proofs.Text.Control.Origin

/-! Recover the live session after committing a guest write. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}
open High (Mapped writeByte storeBytes)
variable {f : MachineData} {p q : Word} {bs : List UInt8}

open Control (Active SourceAt)
open Spec (Code)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {r : Fragment} {last : Nat} {xs' : Code}
  {loc : Option Nat} {lines : List Spec.Line} {P : Invariant} {pending : Spec.Pending}


theorem Kept.active (k : Kept m.data u.data) (h : Active w env shadow loc lines pc s m)
    (rep : Block.Represents (located dst s) u) (guest : Guest xs u.data) :
    Active w {env with bytes:=xs} shadow loc lines dst s u := by
  have pers := h.saved.persistent
  have vars := h.saved.variables
  have fresh : Persistent {env with bytes:=xs} u.data := by
    refine ⟨?_,fun p hp => k.mapped p (pers.mapped p hp),guest,?_,?_⟩
    · obtain ⟨bs,ok⟩ := pers.scratch
      exact ⟨bs,(k.below _ _ (by decide)).trans ok⟩
    · rcases pers.width with ⟨eq,read⟩|⟨eq,read⟩
      · exact .inl ⟨eq,(k.below _ _ (by decide)).trans read⟩
      · exact .inr ⟨eq,(k.below _ _ (by decide)).trans read⟩
    · exact (k.below _ _ (by decide)).trans pers.bar
  exact ⟨⟨⟨h.saved.table,h.saved.cells,h.saved.fits,fresh,
      ⟨(k.below _ _ (by decide)).trans vars.head,(k.below _ _ (by decide)).trans vars.segment,
        vars.types,vars.bindings,vars.segmentBound,vars.unique⟩⟩,h.stored,h.limit,
    rep,k.base.trans h.here.base,k.stack.trans h.here.stack,(k.below _ _ (by decide)).trans h.here.slot,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩

theorem Kept.slot (k : Kept d e) (h : Persistent env d) (hi : i < 512)
    (j : Nat) (le : j < 5) : Mapped e (ptr i + .ofNat 64 j) := by
  apply k.mapped
  apply h.mapped
  have := ptr_eq hi
  unfold StableRange
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem byteStore (h : Block.Represents (located textpc%L.writeByte s) m)
    (addr : s.get .X16 = ptr i) (hi : i < 512) (val : CPU.byte (s.get .X17) = b)
    (slot : Mapped m.data (ptr i+4)) (gas : Nat) :
    let u : MachineState := ⟨setByte m.data i b,textpc%L.writeByte_4⟩
    Block.Represents (located textpc%L.writeByte_4 s) u ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.state.data.pc s.pc
  have := byte_eq hi
  exact ⟨Zero.represents h (High.dataByte data b (by omega : 65536 ≤ (ptr i+4).toNat)) rfl,
    Zero.internal gas h (storeValue data addr val slot)⟩

end GWBasic.Proofs.Text.Guest
