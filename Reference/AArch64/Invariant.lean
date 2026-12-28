import Reference.AArch64.Environment

namespace GWBasic.Reference.AArch64

open GWBasic.AArch64 (loadBytes_written loadBytes_disjoint)

open Kraken.AArch64 (MachineState MachineData)

/-- Kraken's data memory returns the same in-bounds slice as the byte image. -/
theorem loadBytes_slice (bs : List UInt8) (base : Word) (off len : Nat)
    (bound : off + len ≤ bs.length) (fits : bs.length ≤ 2^64) :
    Mem.loadBytes (bs.At base) (base + BitVec.ofNat 64 off) len =
      some ((bs.drop off).take len) := by
  have init : Mem.storeBytes ∅ base bs = bs.At base := by
    apply Std.ExtHashMap.ext_getElem?
    intro k
    simp [Mem.storeBytes, Std.ExtHashMap.getElem?_union]
  rw [← init]
  exact loadBytes_written _ _ _ _ _ bound fits

/-- The immutable part of the BASIC state visible at every dispatch. -/
structure Stores (program : Listing) (s : MachineState) : Prop where
  base : s.data.regs.X20 = listingBase
  count : s.data.regs.X21.toNat = program.statements.length
  fits : listingBase.toNat + program.statements.length * Record.byteSize < 2^64
  fetch (i : Nat) : readLine? s i = program.statements[i]?

structure IsLoaded (program : Listing) (s : MachineState) : Prop extends Stores program s where
  pc : s.pc = executable.startAddr
  cursor : s.data.regs.X19 = listingBase
  remaining : s.data.regs.X22 = s.data.regs.X21
  environment : RepresentsEnv Environment.empty s.data.dmem

theorem load_spec {program : Listing} {s : MachineState} (h : load program = .ok s) :
    IsLoaded program s := by
  unfold load at h
  split at h
  · contradiction
  · rename_i image encoded
    split at h
    · rename_i bound
      cases h
      have spec := encode_spec encoded
      have fits : listingBase.toNat + program.statements.length * Record.byteSize < 2^64 := by
        rwa [← spec.size]
      have count : (UInt64.ofNat program.statements.length).toNat = program.statements.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
        unfold Record.byteSize at fits
        omega
      refine ⟨⟨rfl, count, fits, ?_⟩, rfl, rfl, rfl, RepresentsEnv.initial _⟩
      intro i
      simp only [readLine?, count]
      split
      · rename_i hi
        have len : image.data.toList.length = program.statements.length * Record.byteSize := by
          rw [Array.length_toList, ByteArray.size_data, spec.size]
        have inside : i * Record.byteSize + Record.byteSize ≤ image.data.toList.length := by
          rw [len, ← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hi
        have below : envBase.toNat + zeroSlots.length ≤ listingBase.toNat := by
          rw [zeroSlots, List.length_replicate]
          decide
        rw [listing_read_after_store _ _ _ below i (by unfold Record.byteSize at *; omega),
            loadBytes_slice _ _ _ _ inside (by omega), ← spec.fetch i]
        simp [readAt?, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
      · rename_i hi
        exact (List.getElem?_eq_none (Nat.le_of_not_gt hi)).symm
    · contradiction

/-- At dispatch, X19 points to the current statement, even inside a line. -/
structure Represents (state : BasicState) (s : MachineState) : Prop extends Stores state.program s where
  pc : s.pc = dispatchPC
  environment : RepresentsEnv state.env s.data.dmem
  cursor : ∃ (line : LineNumber) (stmt : Statement),
    state.program.statements[state.index]? = some (line, stmt) ∧
    s.data.regs.X19.toNat = listingBase.toNat + state.index * Record.byteSize ∧
    s.data.regs.X22.toNat = state.program.statements.length - state.index

/-- The entry instruction is the actual CBZ from the Kraken executable. -/
theorem cpu_entry (d : MachineData) :
    cpu ⟨d, executable.startAddr⟩ =
      .ok ⟨d, if d.regs.X22 = 0 then haltPC else dispatchPC⟩ := by
  unfold cpu Kraken.AArch64.Executable.step Kraken.Executable.directivesAtAddress Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  change Kraken.Effects.run 0 (.require_exec_access _ (fun _ =>
    if d.regs.X22.toBitVec.take 64 == 0#64 then
      .done ⟨d, _⟩ else .done ⟨d, _⟩)) = _
  have hz : d.regs.X22.toBitVec = 0#64 ↔ d.regs.X22 = 0 := UInt64.toBitVec_inj
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, beq_iff_eq, hz]
  rw [halt_addr, dispatch_addr]
  split <;> rfl

theorem enter_spec {program : Listing} {s : MachineState} (h : load program = .ok s) :
    ∃ t, cpu s = .ok t ∧
      match BasicState.initial? program with
      | none => t.pc = haltPC
      | some state => Represents state t := by
  rcases s with ⟨d, pc⟩
  have loaded := load_spec h
  have entry : pc = executable.startAddr := loaded.pc
  subst pc
  have count : d.regs.X22.toNat = program.statements.length :=
    (congrArg UInt64.toNat loaded.remaining).trans loaded.count
  have empty : d.regs.X22 = 0 ↔ program.statements = [] := by
    rw [← UInt64.toNat_inj, count]
    simp
  refine ⟨_, cpu_entry d, ?_⟩
  cases lines : program.statements with
  | nil => simp [BasicState.initial?, Listing.first?, lines, empty]
  | cons line rest =>
    simp [BasicState.initial?, Listing.first?, lines, empty]
    refine ⟨⟨loaded.base, loaded.count, loaded.fits, loaded.fetch⟩, rfl, loaded.environment,
      line.1, line.2, ?_, ?_, ?_⟩
    · simp [lines]
    · simp [show d.regs.X19 = listingBase from loaded.cursor]
    · simpa using count

end GWBasic.Reference.AArch64
