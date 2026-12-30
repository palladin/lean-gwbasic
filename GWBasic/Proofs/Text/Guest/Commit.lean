import GWBasic.Proofs.Text.Guest.Active

/-! Commit the one-store replacement and three-store insertion paths. -/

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


theorem replaceByte {old : UInt8} (h : Active w env shadow loc lines textpc%L.writeByte s m)
    (addr : s.get .X16 = ptr i) (hi : i < env.bytes.length) (val : CPU.byte (s.get .X17) = b)
    (slot : Cell m.data i a old) (gas : Nat) :
    ∃ u, Active w {env with bytes:=put a b env.bytes} shadow loc lines textpc%L.writeByte_4 s u ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have table := h.saved.persistent.guest
  have small := Nat.lt_of_lt_of_le hi table.length
  obtain ⟨rep,eq⟩ := byteStore h.here.rep addr small val ⟨old,slot.2.2⟩ gas
  have updated := replaced table hi slot (writeCell (b:=b) small slot.1 slot.2.1) (keepCount small table.count)
  exact ⟨_,(keptByte small).active h rep updated,eq⟩

theorem appendByte (h : Active w env shadow loc lines textpc%L.pokeCommand_56 s m)
    (addr : s.get .X16 = ptr env.bytes.length) (key : s.get .X2 = .ofNat 64 a)
    (size : s.get .X3 = .ofNat 64 (env.bytes.length+1))
    (hi : env.bytes.length < 512) (lt : a < 1048576) (miss : env.bytes.lookup a = none)
    (val : CPU.byte (s.get .X17) = b) (gas : Nat) :
    ∃ u, Active w {env with bytes:=put a b env.bytes} shadow loc lines textpc%L.writeByte_4 s u ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let i := env.bytes.length
  let first : MachineState := ⟨inc m.data i,textpc%L.pokeCommand_60⟩
  let second : MachineState := ⟨record m.data i a,textpc%L.writeByte⟩
  have old := h.here.rep
  have table := h.saved.persistent.guest
  have y := storeCount h.here.base ⟨_,table.count⟩ ((old.state.data.vars _).trans size)
  have firstRep : Block.Represents (located textpc%L.pokeCommand_60 s) first :=
    Zero.represents old (High.data (p:=66032) (old.state.data.pc s.pc) _ (by decide) (by decide)) rfl
  have k₁ : Kept m.data first.data := keptCount
  have pos := ptr_eq hi
  have z := storeKey ((firstRep.state.data.vars _).trans addr) ((firstRep.state.data.vars _).trans key)
    (fun j hj => k₁.slot h.saved.persistent hi j (by omega))
  have secondRep : Block.Represents (located textpc%L.writeByte s) second :=
    Zero.represents firstRep (High.dataBytes (p:=ptr i) (firstRep.state.data.pc s.pc)
      ((BitVec.ofNat 32 a).toBytes 4) (by unfold i;omega)
      (by change (ptr i).toNat+4 ≤ 2^64;unfold i;omega)) rfl
  have k₂ : Kept m.data second.data := k₁.trans (keptKey hi)
  obtain ⟨rep,eq⟩ := byteStore secondRep addr hi val (k₂.slot h.saved.persistent hi 4 (by decide)) gas
  have updated := appended table hi miss (writeRecord (b:=b) hi lt) (keepCount hi (newCount hi))
  exact ⟨_,(k₂.trans (keptByte hi)).active h rep updated,
    (Zero.internal (gas+2) old y).trans ((Zero.internal (gas+1) firstRep z).trans eq)⟩

end GWBasic.Proofs.Text.Guest
