import GWBasic.Proofs.Text.Guest.Memory

/-! Read back a new or updated guest byte and prove that every other slot survives. -/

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


abbrev Stored (d : MachineData) (i a : Nat) :=
  Mem.loadBytes d.dmem (ptr i) 4 = some ((BitVec.ofNat 32 a).toBytes 4)

theorem writeCell (hi : i < 512) (lt : a < 1048576) (key : Stored d i a) :
    Change d (setByte d i b) i a b := by
  have pos := ptr_eq hi
  have endPos := byte_eq hi
  refine ⟨⟨lt,(High.apart _ _ _ (by omega) (.inr (by omega))).trans key,High.getByte ..⟩,?_⟩
  intro j k v hj ne cell
  exact cell.outside (p:=ptr i+4) (bs:=[b]) hj (by simp;omega) (by simp;omega)

theorem writeRecord (hi : i < 512) (lt : a < 1048576) :
    Change d (setByte (record d i a) i b) i a b := by
  have key : Stored (record d i a) i a :=
    High.readBytes (inc d i) (ptr i) ((BitVec.ofNat 32 a).toBytes 4)
      (by change 4 ≤ 2^64;decide)
  have change := writeCell (b:=b) hi lt key
  refine ⟨change.value,?_⟩
  intro j k v hj ne cell
  apply change.kept hj ne
  have old : Cell (inc d i) j k v :=
    cell.outside (p:=66032) (bs:=(BitVec.ofNat 64 (i+1)).toBytes 8) hj
      (by change 66032+8 ≤ 2^64;decide) (.inl (by change 66032+8 ≤ _;omega))
  have pos := ptr_eq hi
  exact old.outside (p:=ptr i) (bs:=(BitVec.ofNat 32 a).toBytes 4) hj
    (by change (ptr i).toNat+4 ≤ 2^64;omega)
    (by change (ptr i).toNat+4 ≤ 139264+8*j ∨ _;omega)

theorem keepCount (hi : i < 512) (count : HasWord d 66032 n) :
    HasWord (setByte d i b) 66032 n := by
  have := byte_eq hi
  exact (High.apart _ _ _ (by decide) (.inr (by change 66032+8 ≤ _;omega))).trans count

theorem newCount (hi : i < 512) : HasWord (record d i a) 66032 (i+1) := by
  have := ptr_eq hi
  exact (High.otherBytes _ ((BitVec.ofNat 32 a).toBytes 4) _
    (by change (ptr i).toNat+4 ≤ 2^64;omega) (by decide) (.inr (by change 66032+8 ≤ _;omega))).trans
      (High.read d 66032 (.ofNat 64 (i+1)))

end GWBasic.Proofs.Text.Guest
