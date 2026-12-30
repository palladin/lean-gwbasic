import GWBasic.Proofs.AArch64.State
import GWBasic.Proofs.AArch64.Memory

namespace GWBasic.AArch64.CPU

open GWBasic.AArch64.Machine

open Kraken.AArch64 (MachineState MachineData Reg64s XReg)
open GWBasic.AArch64 (loadBytes_written loadBytes_disjoint)

/-- All 64 KiB are mapped even though the abstract workspace is sparse.
Zero and carry select unsigned branches. Signed less-than tests N ≠ V. -/
structure DataRep (s : State) (d : MachineData) : Prop where
  vars : ∀ r, (d.regs.getXReg r).toBitVec = s.get r
  mem : ∀ a : Word, a.toNat < 65536 →
    Mem.loadBytes d.dmem a 1 = some [s.mem[a]?.getD 0]

  equal : d.status.z = s.equal
  ge : d.status.c = s.ge
  signedLT : (d.status.n != d.status.v) = s.signedLT

structure Represents (s : State) (t : MachineState) : Prop where
  pc : t.pc = s.pc
  data : DataRep s t.data

variable {s : State} {d : MachineData} {t : MachineState}

theorem mask_lt (a : Word) : (mask a).toNat < 65536 := by
  rw [mask, BitVec.toNat_and]
  exact Nat.lt_succ_of_le Nat.and_le_right

theorem initial_represents : Represents {} initial := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · intro r; simp [State.get]; cases r <;> rfl
  · intro a ha
    have read := loadBytes_written ∅ (List.replicate 65536 0) 0 a.toNat 1
      (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide)
    simpa [-List.reduceReplicate, initial, List.drop_replicate, List.take_replicate,
      Nat.min_eq_left (show 1 ≤ 65536 - a.toNat by omega)] using read

theorem DataRep.pc (h : DataRep s d) (p : Int64) : DataRep { s with pc := p } d :=
  ⟨h.vars, h.mem, h.equal, h.ge, h.signedLT⟩

theorem DataRep.write (h : DataRep s d) (a : Word) (b : UInt8) :
    DataRep (s.write a b) (transfer d a b) := by
  refine ⟨h.vars, ?_, h.equal, h.ge, h.signedLT⟩
  intro i hi
  have ha := mask_lt a
  change Mem.loadBytes (Mem.storeBytes d.dmem (mask a) [b]) i 1 = _
  by_cases same : mask a = i
  · subst i
    simpa [State.write] using loadBytes_written d.dmem [b] (mask a) 0 1 (by simp) (by simp)
  · rw [loadBytes_disjoint, h.mem _ hi]
    · simp [State.write, Std.ExtHashMap.getElem?_insert, same]
    · simp; omega
    · omega
    · rw [← BitVec.toNat_inj] at same
      rw [List.length_singleton]
      omega

private theorem transfer_all (h : DataRep s d) (entries : List (UInt8 × Nat)) :
    DataRep (entries.foldl (fun w (b, i) => w.write (.ofNat 64 i) b) s)
      (entries.foldl (fun m (b, i) => transfer m (.ofNat 64 i) b) d) := by
  induction entries generalizing s d with
  | nil => exact h
  | cons p _ ih => exact ih (h.write _ _)

theorem submit_represents (h : Represents s t) (line : List UInt8) :
    Represents (submit s line) (Machine.submit t line) := by
  constructor
  · suffices ∀ xs : List (UInt8 × Nat), ∀ w : State,
        (xs.foldl (fun q (b, i) => q.write (.ofNat 64 i) b) w).pc = w.pc from
      (this _ { s with pc := 0 }).symm
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons p ps ih => intro w; exact ih (w.write _ _)
  · exact transfer_all (h.data.pc 0) _

def assign (d : MachineData) (r : XReg) (v : Word) : MachineData :=
  { d with regs := d.regs.setXReg r v }

set_option maxHeartbeats 1500000 in
private theorem get_set (rs : Reg64s) (r q : XReg) (v : Word) :
    ((rs.setXReg r v).getXReg q).toBitVec =
      if r = q then v else (rs.getXReg q).toBitVec := by
  cases r <;> cases q <;> rfl

theorem DataRep.put (h : DataRep s d) (r : XReg) (v : Word) :
    DataRep (s.put r v) (assign d r v) := by
  refine ⟨?_, h.mem, h.equal, h.ge, h.signedLT⟩
  intro q
  rw [assign, get_set, h.vars]
  by_cases same : r = q <;> simp [same, State.put, State.get, Std.ExtHashMap.getElem?_insert]

end GWBasic.AArch64.CPU
