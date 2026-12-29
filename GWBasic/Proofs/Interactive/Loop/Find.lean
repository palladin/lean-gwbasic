import GWBasic.Proofs.Interactive.Loop.Leave
import GWBasic.Proofs.Interactive.Loop.Position

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Code NumericType)
open Packed Arithmetic
open Stack (tagOf)

variable {m : CPU.State} {stop n : Nat} {xs : Code} {i : Nat} {j : Fin 26} {kind : NumericType}

verify_pc L.seekLoop .. L.seekLoop_68
verify_pc L.nextCounter .. L.nextCounter_4

def lookup : Stack.Lookup pc%L.seekLoop pc%L.noFor pc%L.seekLoop_12 :=
  ⟨pc%L.seekLoop_4,fun _ _ => more (step%L.seekLoop _),
    fun _ _ => (more (step%L.seekLoop_4 _)).trans (more (step%L.seekLoop_8 _))⟩

theorem readTag {b : UInt8} (ptr : m.get .X8 = .ofNat 64 i) (fit : i < 65536)
    (byte : bytesAt m i [b]) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.seekLoop_12 m =
      exec gas (if b = 0 then pc%L.noFor else pc%L.seekLoop_28) t ∧
      Frame m t [.X2,.X27] ∧ t.get .X2 = CPU.widen b := by
  execute_pc L.seekLoop_12 .. L.seekLoop_24
  refine ⟨compared ((m.put .X27 (.ofNat 64 i)).put .X2 (CPU.widen b)) .X2 0,?_,?_,by simp [get_compared,get_put]⟩
  · have eq : CPU.widen b = 0 ↔ b = 0 := Scan.byte_eq (v := 0)
    simp only [compared_eq,beq_iff_eq,get_put,ite_true,ptr,small_mask fit,read_put,
      (bytesAt.cons.mp byte).1,eq]
  keep_registers

theorem position (ptr : m.get .X8 = .ofNat 64 i) (room : i+13 < 65536)
    (small : n < 65536) (mem : bytesAt m (i+12) (Stack.word n))
    (cur : Cursor stop xs m) (gas : Nat) :
    ∃ t, exec (gas+9) pc%L.seekLoop_28 m =
      exec gas (if address stop xs = n then pc%L.nextCounter else pc%L.seekLoop_64) t ∧
      Frame m t [.X0,.X3,.X27] := by
  obtain ⟨lo,tail⟩ := bytesAt.cons.mp mem
  have hi := (bytesAt.cons.mp tail).1
  have join : CPU.widen n.toUInt8 + (CPU.widen (n/256).toUInt8 <<< 8) = .ofNat 64 n := by
    simpa only [Nat.shiftRight_eq_div_pow] using (Store.header (n := n) (by omega))
  have eq : BitVec.ofNat 64 n = BitVec.ofNat 64 (address stop xs) ↔ address stop xs = n := by
    have := cur.fits
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega
  execute_pc L.seekLoop_28 .. L.seekLoop_56
  rw [more (step%L.seekLoop_60 _)]
  simp only [compared_eq,beq_iff_eq,get_put,read_put,ite_true,reduceCtorEq,ite_false,ptr,cur.ptr,
    show (12 : Word) = 12#64 by rfl,show (13 : Word) = 13#64 by rfl,← BitVec.ofNat_add,
    small_mask (by omega : i+12 < 65536),small_mask (by omega : i+13 < 65536),lo,hi,join,
    BitVec.shiftLeft_zero,eq]
  split <;> refine ⟨_,rfl,?_⟩ <;> keep_registers

theorem decode (tag : m.get .X2 = CPU.widen (tagOf j kind)) (gas : Nat) :
    ∃ t, exec (gas+2) pc%L.nextCounter m = exec gas pc%L.nextCounter_8 t ∧
      Frame m t [.X0,.X2] ∧ t.get .X2 = .ofNat 64 (slot j kind) := by
  have eq : ∀ i : Fin 26, (510 : Word) + (CPU.widen (tagOf i kind) <<< 1) = .ofNat 64 (slot i kind) := by
    cases kind <;> decide +kernel
  execute_pc L.nextCounter .. L.nextCounter_4
  refine ⟨_,rfl,?_,?_⟩
  · keep_registers
  simp only [get_put,ite_true,ite_false,reduceCtorEq,tag,eq]

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
