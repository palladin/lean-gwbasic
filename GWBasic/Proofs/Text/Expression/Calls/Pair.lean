import GWBasic.Proofs.Text.Expression.Calls.Access

/-! Read and write two registers at a time, including the second eight-byte access. -/

namespace GWBasic.Proofs.Text.Expression.Calls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At Area)
open ImageIndex (opcode codeSize)
open Machine (reg)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {p q off n cap gas : Nat} {pc dst : Int64} {x y : Word} {r a b : XReg}


open Kraken.AArch64 (RegOrZr)

theorem plus (p : Nat) : addr p + 8 = addr (p+8) := (BitVec.ofNat_add p 8).symm

def pair (d : MachineData) (p : Nat) (x y : Word) : MachineData :=
  High.write (High.write d (addr p) x) (addr (p+8)) y

theorem storePair (h : Space d p) (ok : p+off+16 ≤ 262144) (pc : Int64) (a b : XReg) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.STP (reg a) (reg b) (atSP off)⟩ =
      .ok ⟨pair d (p+off) (CPU.val d a) (CPU.val d b),pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.store i (w := .W64) ((CPU.val d a).take 64) (fun d' =>
      d'.store (i+8) (w := .W64) ((CPU.val d b).take 64) (fun e => .done ⟨e,pc+4⟩)))) = _
  rw [h.check]
  unfold i
  rw [h.offset (by omega),plus]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self]
  rw [High.store (h.word (by omega) (by omega))]
  exact High.store ((h.write (p+off) (CPU.val d a)).word (by omega) (by omega))
    (fun e => .done ⟨e,pc+4⟩)

theorem loadPair (h : Space d p) (ok : off < 2^63) (pc : Int64) (a b : XReg)
    (l : Slot d (p+off) x) (r : Slot d (p+off+8) y) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.LDP (reg a) (reg b) (atSP off)⟩ =
      .ok ⟨CPU.assign (CPU.assign d a x) b y,pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.load i .W64 (fun v d' => d'.load (i+8) .W64
      (fun w e => .done ⟨CPU.assign (CPU.assign e a v) b w,pc+4⟩)))) = _
  rw [h.check]
  unfold i
  rw [h.offset ok,plus,load l,load r]
  rfl

theorem loadOne (h : Space d p) (ok : off < 2^63) (pc : Int64) (a : XReg)
    (l : Slot d (p+off) x) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ ⟨.W64,.LDR (reg a) (.addr (atSP off))⟩ =
      .ok ⟨CPU.assign d a x,pc+4⟩ := by
  let i := BitVec.ofInt 64 ((d.regs.SP.toBitVec.take 64).signed + (Int64.ofNat off).toInt)
  change Kraken.Effects.run 0 ((atSP off).checkSPAlignment d (fun _ =>
    d.load i .W64 (fun v e => .done ⟨CPU.assign e a v,pc+4⟩))) = _
  rw [h.check]
  unfold i
  rw [h.offset ok,load l]
  rfl

end GWBasic.Proofs.Text.Expression.Calls
