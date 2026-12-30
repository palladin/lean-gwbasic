import GWBasic.Proofs.Text.Terminal.Ready

/-! WIDTH changes the persistent text width at X26+424 and resets the column. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)


def setWidth (env : Runtime) (i : Nat) : Runtime := {env with width := i}
def widthStore (d : MachineData) (i : Nat) := High.write d 65960 (.ofNat 64 i)

private theorem widthOther (d : MachineData) (i : Nat) (p : Word) (n : Nat)
    (hi : p.toNat+n ≤ 262144) (apart : 65968 ≤ p.toNat ∨ p.toNat+n ≤ 65960) :
    Mem.loadBytes (widthStore d i).dmem p n = Mem.loadBytes d.dmem p n :=
  High.other d _ n (by decide) (by omega) apart

private theorem widthFields (h : Persistent env d) (ok : i = 40 ∨ i = 80) :
    Persistent (setWidth env i) (widthStore d i) := by
  refine ⟨?_,fun a ha => High.single (h.mapped a ha) _ _,
    ⟨h.guest.length,h.guest.unique,(widthOther _ _ _ _ (by decide) (by decide)).trans h.guest.count,?_⟩,
    .inr ⟨ok,High.read ..⟩,(widthOther _ _ _ _ (by decide) (by decide)).trans h.bar⟩
  · unfold Zero.Mapped
    rw [widthOther _ _ _ _ (by decide) (by decide)]
    exact h.scratch
  · obtain ⟨xs,perm,slots⟩ := h.guest.slots
    have le := h.guest.length
    rw [perm.length_eq] at le
    refine ⟨xs,perm,fun j hj => ⟨(slots j hj).1,?_⟩⟩
    rw [widthOther _ _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega),
      widthOther _ _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)]
    exact (slots j hj).2

theorem resize (h : Active w env shadow loc lines textpc%L.widthValid s m)
    (arg : s.get .X3 = .ofNat 64 i) (ok : i = 40 ∨ i = 80) (gas : Nat) :
    ∃ b, Active w (setWidth env i) shadow loc lines textpc%L.widthValid_4 s b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have rep := h.here.rep
  have data : CPU.DataRep s (widthStore m.data i) :=
    High.data (rep.state.data.pc s.pc) _ (by decide) (by decide)
  have old := h.saved.persistent
  have mapped : Zero.Mapped m.data 65960 := by
    rcases old.width with a|a <;> exact ⟨_,a.2⟩
  have step := rawStore (pc:=textpc%L.widthValid) (off:=424) (reg:=.X3) h.here.base
    (by decide) ((rep.state.data.vars .X3).trans arg) mapped
  have after := Zero.represents (dst:=textpc%L.widthValid_4) rep data rfl (by decide +kernel)
  have vars := h.saved.variables
  refine ⟨⟨widthStore m.data i,textpc%L.widthValid_4⟩,⟨⟨⟨h.saved.table,h.saved.cells,h.saved.fits,widthFields old ok,
      ⟨(widthOther _ _ _ _ (by decide) (by decide)).trans vars.head,
        (widthOther _ _ _ _ (by decide) (by decide)).trans vars.segment,
        vars.types,vars.bindings,vars.segmentBound,vars.unique⟩⟩,h.stored,h.limit,
    after,h.here.base,h.here.stack,
    (widthOther _ _ _ _ (by decide) (by decide)).trans h.here.slot,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩,
    Zero.internal gas rep step (by decide +kernel) (by exact nofun)⟩

end GWBasic.Proofs.Text.Terminal
