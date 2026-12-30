import GWBasic.AArch64.Console
import GWBasic.Proofs.Interactive.Storage

namespace GWBasic.Proofs.Text

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState)

private def copy (d : MachineData) (start : Nat) (bs : List UInt8) :=
  (bs.zipIdx start).foldl (fun m (b, i) => Machine.transfer m (.ofNat 64 i) b) d

private theorem registers (d : MachineData) (start : Nat) (bs : List UInt8) :
    (copy d start bs).regs = d.regs ∧ (copy d start bs).status = d.status := by
  induction bs generalizing d start with
  | nil => exact ⟨rfl, rfl⟩
  | cons b _ ih => exact ih (Machine.transfer d (.ofNat 64 start) b) (start + 1)

private theorem small (i : Nat) (lt : i < 256) : (mask (.ofNat 64 i)).toNat = i := by
  rw [mask, BitVec.toNat_and]
  change ((i % 2^64) &&& (2^16 - 1)) = i
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem outside (d : MachineData) (start : Nat) (bs : List UInt8)
    (fits : start + bs.length ≤ 256) (a : Word) (size : Nat)
    (addr : a.toNat + size ≤ 262144)
    (apart : a.toNat + size ≤ start ∨ start + bs.length ≤ a.toNat) :
    Mem.loadBytes (copy d start bs).dmem a size = Mem.loadBytes d.dmem a size := by
  induction bs generalizing d start with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at fits apart
    change Mem.loadBytes (copy (Machine.transfer d (.ofNat 64 start) b)
      (start+1) bs).dmem a size = _
    rw [ih _ _ (by omega) (by omega)]
    apply loadBytes_disjoint
    · rw [small _ (by omega), List.length_singleton]
      omega
    · omega
    · rw [small _ (by omega), List.length_singleton]
      omega

private theorem inside (d : MachineData) (start : Nat) (bs : List UInt8)
    (fits : start + bs.length ≤ 256) (i : Nat) (hi : i < bs.length) :
    Mem.loadBytes (copy d start bs).dmem (.ofNat 64 (start+i)) 1 = some [bs[i]] := by
  induction bs generalizing d start i with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.length_cons] at fits
    change Mem.loadBytes (copy (Machine.transfer d (.ofNat 64 start) b)
      (start+1) bs).dmem _ 1 = _
    cases i with
    | zero =>
      have addr : (BitVec.ofNat 64 start).toNat = start := Nat.mod_eq_of_lt (by omega)
      have mask_eq : mask (.ofNat 64 start) = .ofNat 64 start :=
        BitVec.toNat_inj.mp ((small _ (by omega)).trans addr.symm)
      refine (outside (Machine.transfer d (.ofNat 64 start) b) (start+1) bs (by omega)
        (.ofNat 64 start) 1 (by omega) (by omega)).trans ?_
      simp only [Machine.transfer, mask_eq]
      simpa using loadBytes_written d.dmem [b] (.ofNat 64 start) 0 1 (by simp) (by simp)
    | succ i =>
      rw [show start + (i+1) = start+1+i by omega]
      exact ih _ _ (by omega) i (Nat.lt_of_succ_lt_succ hi)

/-- Every submission starts at the command vector. The CPU keeps all
registers, stack, flags and memory beyond the terminating zero. -/
structure Transferred (s : MachineState) (line : List UInt8) (t : MachineState) : Prop where
  entry : t.pc = 0
  regs : t.data.regs = s.data.regs
  flags : t.data.status = s.data.status
  input : ∀ i (hi : i < (line ++ [0]).length),
    Mem.loadBytes t.data.dmem (.ofNat 64 i) 1 = some [(line ++ [0])[i]]
  preserved : ∀ (a : Word) (size : Nat), line.length < a.toNat → a.toNat + size ≤ 262144 →
    Mem.loadBytes t.data.dmem a size = Mem.loadBytes s.data.dmem a size

theorem submit_transfers (s : MachineState) {line : List UInt8} (ok : LineOK line) :
    Transferred s line (Machine.submit s line) := by
  have bound := ok.bound
  unfold capacity at bound
  have fits : 0 + (line ++ [0]).length ≤ 256 := by simp; omega
  have kept := registers s.data 0 (line ++ [0])
  refine ⟨rfl, kept.1, kept.2, ?_, ?_⟩
  · intro i hi
    have read := inside s.data 0 _ fits i hi
    rw [Nat.zero_add] at read
    exact read
  · intro a size ha top
    exact outside s.data 0 _ fits a size top (.inr (by simp; omega))

theorem workspace_zero (a : Word) (h : a.toNat < 262144) :
    Mem.loadBytes Console.workspace.data.dmem a 1 = some [0] := by
  have read := loadBytes_written ∅ (List.replicate 262144 0) 0 a.toNat 1
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide)
  simpa [-List.reduceReplicate, Console.workspace, List.drop_replicate, List.take_replicate,
    Nat.min_eq_left (show 1 ≤ 262144 - a.toNat by omega)] using read

end GWBasic.Proofs.Text
