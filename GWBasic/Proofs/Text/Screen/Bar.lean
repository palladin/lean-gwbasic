import GWBasic.Proofs.Text.Screen.Memory
import GWBasic.Proofs.Text.Control.Origin

/-! The bar switch shares no bytes with the editor, variables, saved
stack pointer, guest addresses, or width word. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

theorem unchanged (d : MachineData) (onBar : Bool) (p : Word) (n : Nat)
    (hi : p.toNat+n ≤ 262144) (apart : 65976 ≤ p.toNat ∨ p.toNat+n ≤ 65968) :
    Mem.loadBytes (setBar d onBar).dmem p n = Mem.loadBytes d.dmem p n :=
  High.other d _ n (by decide) (by omega) apart

private theorem guest (h : Guest env.bytes d) (onBar : Bool) :
    Guest env.bytes (setBar d onBar) := by
  refine ⟨h.length,h.unique,?_,?_⟩
  · unfold HasWord
    rw [unchanged _ _ _ _ (by decide) (by decide)]
    exact h.count
  · obtain ⟨xs,perm,slots⟩ := h.slots
    have le := h.length
    rw [perm.length_eq] at le
    refine ⟨xs,perm,fun i hi => ⟨(slots i hi).1,?_⟩⟩
    rw [unchanged _ _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega),
      unchanged _ _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)]
    exact (slots i hi).2

theorem persistent (h : Persistent env d) (onBar : Bool) :
    Persistent {env with keyBar := onBar} (setBar d onBar) := by
  refine ⟨?_,fun p range => High.single (h.mapped p range) _ _,guest h.guest onBar,?_,?_⟩
  · unfold Zero.Mapped
    rw [unchanged _ _ _ _ (by decide) (by decide)]
    exact h.scratch
  · simp only [HasWord,unchanged d onBar 65960 8 (by decide) (by decide)]
    exact h.width
  · cases onBar <;> exact High.read _ _ _

theorem saved (h : Saved w env shadow s m) (onBar : Bool) (dst : Int64) :
    Saved w {env with keyBar := onBar} shadow s ⟨setBar m.data onBar,dst⟩ := by
  refine ⟨h.table,h.cells,h.fits,persistent h.persistent onBar,?_,?_,
    h.variables.types,h.variables.bindings,h.variables.segmentBound,h.variables.unique⟩
  · exact (unchanged m.data onBar 65952 8 (by decide) (by decide)).trans h.variables.head
  · exact (unchanged m.data onBar 65976 8 (by decide) (by decide)).trans h.variables.segment

theorem update (h : Active w env shadow loc lines (address onBar) s m)
    (value : onBar = false → s.get .X0 = 1) (gas : Nat) :
    ∃ b, Active w {env with keyBar := onBar} shadow loc lines (next onBar) s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.here.rep
  have ok : CPU.DataRep s m.data := rep.state.data.pc s.pc
  have after : CPU.DataRep s (setBar m.data onBar) := High.data ok _ (by decide) (by decide)
  have raw : onBar = false → m.data.regs.X0 = 1 := by
    intro off
    have eq : m.data.regs.X0.toBitVec = (1 : UInt64).toBitVec := (ok.vars .X0).trans (value off)
    exact UInt64.toBitVec_inj.mp eq
  have slot : Zero.Mapped m.data 65968 := ⟨_,h.saved.persistent.bar⟩
  have step := store h.here.base slot raw
  have new := Zero.represents (dst := next onBar) rep after rfl (by cases onBar <;> decide +kernel)
  refine ⟨_,⟨⟨saved h.saved onBar _,h.stored,h.limit,new,h.here.base,h.here.stack,?_,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩,?_⟩
  · exact (unchanged m.data onBar 65936 8 (by decide) (by decide)).trans h.here.slot
  · exact Zero.internal gas rep step (by cases onBar <;> decide +kernel)
      (by cases onBar <;> exact nofun)

end GWBasic.Proofs.Text.Screen
