import GWBasic.Proofs.Text.Guest.Update
import GWBasic.Proofs.Text.HighStore

/-! The guest table and its count lie above all interpreter state words. -/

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


structure Kept (d e : MachineData) : Prop where
  stack : e.regs.SP = d.regs.SP
  base : e.regs.X26 = d.regs.X26
  mapped : ∀ q, Mapped d q → Mapped e q
  below : ∀ (q : Word) (n : Nat), q.toNat+n ≤ 66032 →
    Mem.loadBytes e.dmem q n = Mem.loadBytes d.dmem q n

theorem Kept.trans (h : Kept d e) (g : Kept e f) : Kept d f :=
  ⟨g.stack.trans h.stack,g.base.trans h.base,fun q hq => g.mapped q (h.mapped q hq),
    fun q n hi => (g.below q n hi).trans (h.below q n hi)⟩

theorem kept (d : MachineData) (p : Word) (bs : List UInt8)
    (lo : 66032 ≤ p.toNat) (hi : p.toNat+bs.length ≤ 2^64) : Kept d (storeBytes d p bs) :=
  ⟨rfl,rfl,fun _ mapped => mapped.store _ _,
    fun _ _ h => High.otherBytes _ _ _ hi (by omega) (.inr (by omega))⟩

theorem ptr_eq (h : i < 512) : (ptr i).toNat = 139264+8*i := by
  rw [ptr,BitVec.toNat_ofNat];omega

theorem byte_eq (h : i < 512) : (ptr i+4).toNat = 139264+8*i+4 := by
  rw [BitVec.toNat_add,ptr_eq h,show (4 : Word).toNat = 4 from rfl];omega

theorem Cell.outside (h : Cell d j k b) (hi : j < 512) (lt : p.toNat+bs.length ≤ 2^64)
    (sep : p.toNat+bs.length ≤ 139264+8*j ∨ 139264+8*j+5 ≤ p.toNat) :
    Cell (storeBytes d p bs) j k b := by
  have := ptr_eq hi
  have := byte_eq hi
  exact ⟨h.1,(High.otherBytes _ _ _ lt (by omega) (by omega)).trans h.2.1,
    (High.otherBytes _ _ _ lt (by omega) (by omega)).trans h.2.2⟩

def inc (d : MachineData) (i : Nat) := High.write d 66032 (.ofNat 64 (i+1))
def newKey (d : MachineData) (i a : Nat) := storeBytes d (ptr i) ((BitVec.ofNat 32 a).toBytes 4)
def record (d : MachineData) (i a : Nat) := newKey (inc d i) i a
def setByte (d : MachineData) (i : Nat) (b : UInt8) := writeByte d (ptr i+4) b

theorem keptCount : Kept d (inc d i) :=
  kept d 66032 ((BitVec.ofNat 64 (i+1)).toBytes 8) (by decide)
    (by change 66032+8 ≤ 2^64;decide)

theorem keptKey (hi : i < 512) : Kept d (newKey d i a) := by
  have := ptr_eq hi
  exact kept d (ptr i) ((BitVec.ofNat 32 a).toBytes 4) (by omega)
    (by change (ptr i).toNat + 4 ≤ 2^64;omega)

theorem keptByte (hi : i < 512) : Kept d (setByte d i b) := by
  have := byte_eq hi
  exact kept d (ptr i+4) [b] (by omega) (by simp;omega)

end GWBasic.Proofs.Text.Guest
