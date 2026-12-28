import GWBasic.Proofs.AArch64.Memory
import GWBasic.AArch64.Keyboard.Runner
import GWBasic.Spec.Keyboard
import GWBasic.AArch64.Machine

namespace GWBasic.AArch64.Keyboard

open GWBasic.Core
open GWBasic.Spec.Keyboard

open Kraken.AArch64 (MachineData MachineState)
open GWBasic.AArch64 (Word loadBytes_written loadBytes_disjoint)

set_option maxRecDepth 4096 in
theorem decode_eq (addr : Int64) :
    PC.decode addr =
      ([(0x3e8, PC.startup), (0x4a4, .ready), (0x424, .editing), (0x498, .readKey),
        (0x49c, .putByte), (0x4c4, .clearScreen),
        (0x4a0, .closed)].lookup addr).getD .internal := by
  unfold PC.decode editingPC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

set_option maxRecDepth 4096 in
theorem editingPC_eq : editingPC = 0x424 := by
  unfold editingPC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

def phasePC : Phase → Int64
  | .startup => 0x3e8
  | .ready => 0x4a4
  | .editing => 0x424

def address (i : Nat) : Word := 0x600 + BitVec.ofNat 64 i

private theorem address_nat {i : Nat} (h : i ≤ capacity) :
    (address i).toNat = 0x600 + i := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  change (0x600 + i) % 2^64 = 0x600 + i
  unfold capacity at h
  omega

/-- All 255 cells are mapped. Only the bytes before X19 belong to the
current line. Backspace and reset need not overwrite discarded bytes. -/
def Buffer (line : List UInt8) (m : DataMem) : Prop :=
  ∀ i, i < capacity → ∃ b : UInt8, Mem.loadBytes m (address i) 1 = some [b] ∧
    ∀ h : i < line.length, b = line[i]

theorem Buffer.initial : Buffer [] initial.data.dmem := by
  intro i hi
  refine ⟨0, ?_, by simp⟩
  have read := loadBytes_written (Mem.storeBytes ∅ 0x700 banner) (List.replicate capacity 0) 0x600 i 1
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide)
  simp only [List.drop_replicate, List.take_replicate, Nat.min_eq_left (show 1 ≤ capacity - i by omega)] at read
  exact read

variable {line : List UInt8} {m : DataMem}

theorem Buffer.prefill (bound : line.length ≤ capacity) :
    Buffer line (Mem.storeBytes Keyboard.initial.data.dmem 0x600 line) := by
  intro i hi
  by_cases inside : i < line.length
  · refine ⟨line[i], ?_, fun _ => rfl⟩
    have read := loadBytes_written Keyboard.initial.data.dmem line 0x600 i 1
      (by omega) (by unfold capacity at bound; omega)
    rw [List.drop_eq_getElem_cons inside] at read
    exact read
  · obtain ⟨b, read, _⟩ := Buffer.initial i hi
    refine ⟨b, ?_, fun h => (inside h).elim⟩
    rw [loadBytes_disjoint, read]
    all_goals
      simp only [address_nat (Nat.le_of_lt hi), show (0x600 : Word).toNat = 1536 by decide]
      unfold capacity at *
      omega

theorem Buffer.erase (h : Buffer line m) : Buffer line.dropLast m := by
  intro i hi
  obtain ⟨b, read, value⟩ := h i hi
  refine ⟨b, read, fun hn => ?_⟩
  rw [List.getElem_dropLast]
  exact value _

theorem Buffer.append (h : Buffer line m) (room : line.length < capacity) (byte : UInt8) :
    Buffer (line ++ [byte]) (Mem.storeBytes m (address line.length) [byte]) := by
  intro i hi
  by_cases atEnd : i = line.length
  · subst i
    refine ⟨byte, ?_, fun hn => (List.getElem_concat_length rfl hn).symm⟩
    simpa using loadBytes_written m [byte] (address line.length) 0 1 (by simp) (by simp)
  · obtain ⟨b, read, val⟩ := h i hi
    refine ⟨b, ?_, fun hn => ?_⟩
    · rw [loadBytes_disjoint, read]
      all_goals
        simp only [address_nat (Nat.le_of_lt room), address_nat (Nat.le_of_lt hi),
          List.length_singleton]
        unfold capacity at *
        omega
    · have lt : i < line.length := by simp at hn; omega
      rw [List.getElem_append_left lt]
      exact val lt

structure Editor (line : List UInt8) (d : MachineData) : Prop where
  bound : line.length ≤ capacity
  cursor : d.regs.X19.toNat = 0x600 + line.length
  buffer : Buffer line d.dmem

/-- For the startup banner, X20 points at the first unread byte and X19
points one past the end. -/
structure Reader (bytes : List UInt8) (d : MachineData) : Prop where
  bound : d.regs.X19.toNat = d.regs.X20.toNat + bytes.length
  read : ∀ i, (h : i < bytes.length) →
    Mem.loadBytes d.dmem (d.regs.X20.toBitVec + BitVec.ofNat 64 i) 1 = some [bytes[i]]
  buffer : Buffer [] d.dmem

theorem Reader.initial : Reader banner initial.data := by
  refine ⟨by decide, ?_, Buffer.initial⟩
  intro i hi
  change Mem.loadBytes (Mem.storeBytes (Mem.storeBytes ∅ 0x700 banner)
    0x600 (List.replicate capacity 0)) (0x700 + BitVec.ofNat 64 i) 1 = _
  have small : banner.length ≤ 255 := by decide
  have addr : (0x700 + BitVec.ofNat 64 i).toNat = 0x700 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    change (0x700 + i) % 2^64 = 0x700 + i
    omega
  rw [loadBytes_disjoint, loadBytes_written _ _ _ _ _ (by omega) (by omega)]
  · rw [List.drop_eq_getElem_cons hi]; rfl
  · rw [List.length_replicate]; decide
  · rw [addr]; omega
  · left
    rw [List.length_replicate, addr]
    exact Nat.le_trans (show (0x600 : Word).toNat + capacity ≤ 0x700 by decide)
      (Nat.le_add_right _ _)

structure Represents (s : State) (t : MachineState) : Prop where
  pc : t.pc = phasePC s.phase
  memory : match s.phase with
    | .startup => Reader banner t.data
    | .ready | .editing => Editor s.line t.data

theorem initial_represents : Represents boot initial :=
  ⟨rfl, Reader.initial⟩

theorem Editor.pointer {d : MachineData} (h : Editor line d) :
    d.regs.X19.toBitVec = address line.length := by
  rw [← BitVec.toNat_inj, address_nat h.bound]
  exact h.cursor

end GWBasic.AArch64.Keyboard
