import GWBasic.Proofs.Text.HighStore
import GWBasic.Proofs.Text.Evaluation.Focus

/-! Writes to the screen argument slots preserve all live BASIC state, including the temporary string counter. -/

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

open High (storeBytes Mapped)

structure Buffer (p : Word) (bs : List UInt8) : Prop where
  low : 65992 ≤ p.toNat
  high : p.toNat+bs.length ≤ 66032

theorem Buffer.same (buf : Buffer p bs) (d : MachineData) (q : Word) (n : Nat)
    (hi : q.toNat+n ≤ 262144) (apart : q.toNat+n ≤ 65992 ∨ 66032 ≤ q.toNat) :
    Mem.loadBytes (storeBytes d p bs).dmem q n = Mem.loadBytes d.dmem q n := by
  have := buf.low
  have := buf.high
  exact High.otherBytes d bs n (by omega) (by omega) (by omega)

theorem Buffer.guest (buf : Buffer p bs) (h : Guest env.bytes d) :
    Guest env.bytes (storeBytes d p bs) := by
  refine ⟨h.length,h.unique,(buf.same _ _ _ (by decide) (by decide)).trans h.count,?_⟩
  obtain ⟨xs,perm,slots⟩ := h.slots
  have le := h.length
  rw [perm.length_eq] at le
  refine ⟨xs,perm,fun i hi => ⟨(slots i hi).1,?_⟩⟩
  rw [buf.same _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega),
    buf.same _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)]
  exact (slots i hi).2

theorem Buffer.persistent (buf : Buffer p bs) (h : Persistent env d) :
    Persistent env (storeBytes d p bs) := by
  refine ⟨?_,fun a ha => Mapped.store (h.mapped a ha) _ _,buf.guest h.guest,?_,
    (buf.same _ _ _ (by decide) (by decide)).trans h.bar⟩
  · unfold Zero.Mapped
    rw [buf.same _ _ _ (by decide) (by decide)]
    exact h.scratch
  · simp only [HasWord,buf.same d 65960 8 (by decide) (by decide)]
    exact h.width

theorem write (h : Active w env shadow loc lines pc s m) (buf : Buffer p bs)
    (action : Machine.cpu ImageIndex.code.labels ⟨m.data,pc⟩ (opcode pc) =
      .ok ⟨storeBytes m.data p bs,dst⟩)
    (gas : Nat) (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize dst := by decide +kernel)
    (plain : opcode pc ≠ ⟨.W64, .RET (Machine.reg .X30)⟩ := by exact nofun) :
    let u : MachineState := ⟨storeBytes m.data p bs,dst⟩
    Active w env shadow loc lines dst s u ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have rep := h.here.rep
  have data := High.dataBytes (p:=p) (rep.state.data.pc s.pc) bs
    (by have := buf.low;omega) (by have := buf.high;omega)
  have vars := h.saved.variables
  refine ⟨⟨⟨⟨h.saved.table,h.saved.cells,h.saved.fits,buf.persistent h.saved.persistent,
      ⟨(buf.same _ _ _ (by decide) (by decide)).trans vars.head,
        (buf.same _ _ _ (by decide) (by decide)).trans vars.segment,
        vars.types,vars.bindings,vars.segmentBound,vars.unique⟩⟩,h.stored,h.limit,
    Zero.represents rep data rfl valid,h.here.base,h.here.stack,
    (buf.same _ _ _ (by decide) (by decide)).trans h.here.slot,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,h.origin,h.column,h.frames⟩,
    Zero.internal gas rep action bound plain⟩

theorem mapped (h : Persistent env d) (lo : 65992 ≤ p.toNat) (hi : p.toNat+n ≤ 66032) :
    ∃ bytes, Mem.loadBytes d.dmem p n = some bytes := by
  apply High.mappedBytes
  intro i lt
  apply h.mapped
  unfold StableRange
  rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega

end GWBasic.Proofs.Text.Terminal
