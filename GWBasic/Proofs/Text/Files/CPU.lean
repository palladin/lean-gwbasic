import GWBasic.AArch64.ProgramFile
import GWBasic.Proofs.Interactive.Storage
import GWBasic.Proofs.AArch64.Memory

/-! A small register view for the quoted file parser. All other
registers remain zero, including the return address. -/

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000


def data (line : List UInt8) (i j k : Nat) (verb b : UInt8) (flags : StatusFlags)
    (out : UInt8 := 0) : MachineData := {
  regs := { X0 := out.toUInt64, X1 := i.toUInt64, X2 := j.toUInt64,
            X3 := verb.toUInt64, X4 := b.toUInt64, X5 := k.toUInt64 }
  dmem := Mem.storeBytes ∅ 0 (line ++ [0])
  status := flags }

def finish (line : List UInt8) (s : MachineState) : Except Fault Command := do
  let r := s.data.regs
  let bytes := (line.drop r.X1.toNat).take (r.X2.toNat - r.X1.toNat)
  let name := String.ofList (bytes.map (Char.ofNat ·.toNat))
  match r.X0.toNat with
  | 0 => return .ordinary
  | 1 => return .load name
  | 2 => return .save name
  | 3 => return .missing
  | 4 => return .badName
  | 5 => return .syntax
  | _ => throw (.cpu "Invalid file command")

def run (line : List UInt8) (gas : Nat) (pc : Int64) (i j k : Nat)
    (verb b : UInt8) (flags : StatusFlags) (out : UInt8 := 0) :=
  AArch64.ProgramFile.execute gas ⟨data line i j k verb b flags out,pc⟩ >>= finish line

def fetch (d : MachineData) (pc : Int64) :=
  (Kraken.AArch64.Executable.step Keyboard.Files.executable ⟨d,pc⟩ .done).run 0

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

theorem first (xs : List UInt8) : AArch64.ProgramFile.parse xs =
    run xs (9*xs.length+80) 4096 0 0 0 0 0 ⟨false,false,false,false⟩ := by rfl

theorem step {a a' : Int64} {i' j' k' : Nat} {verb' b' out out' : UInt8} {f' : StatusFlags}
    (pos : a ≠ 0)
    (eq : fetch (data line i j k verb b f out) a =
      .ok ⟨data line i' j' k' verb' b' f' out',a'⟩) :
    run line (gas+1) a i j k verb b f out = run line gas a' i' j' k' verb' b' f' out' := by
  unfold fetch at eq
  unfold run
  rw [AArch64.ProgramFile.execute]
  simp only [beq_iff_eq, pos, ↓reduceIte, eq]

theorem mapped (xs : List UInt8) (ok : LineOK xs) {n : Nat} (le : n ≤ xs.length) :
    Mem.loadBytes (Mem.storeBytes ∅ 0 (xs ++ [0])) (.ofNat 64 n) 1 =
      some [xs[n]?.getD 0] := by
  have bound := ok.bound
  unfold capacity at bound
  have h := loadBytes_written ∅ (xs ++ [0]) 0 n 1 (by simp; omega) (by simp; omega)
  rw [show (0 : BitVec 64) + BitVec.ofNat 64 n = BitVec.ofNat 64 n by simp] at h
  rw [h, List.drop_append_of_le_length le]
  cases eq : xs.drop n with
  | nil =>
    have := congrArg List.length eq
    rw [List.length_drop, List.length_nil] at this
    rw [List.getElem?_eq_none (by omega)]
    rfl
  | cons a rest =>
    have head := congrArg List.head? eq
    rw [List.head?_drop] at head
    rw [head]
    rfl

end GWBasic.Proofs.Text.Files.Parser
