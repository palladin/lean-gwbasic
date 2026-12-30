import GWBasic.Proofs.Text.Expression.Calls.Store

/-! Connect one- and two-register restores to the symbolic CPU. Both preserve the entire high workspace. -/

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

open Kraken.AArch64 (Instr)


def ldp (a b : XReg) (off : Nat) : Instr := ⟨.W64,.LDP (reg a) (reg b) (atSP off)⟩
def ldr (a : XReg) (off : Nat) : Instr := ⟨.W64,.LDR (reg a) (.addr (atSP off))⟩

theorem two (h : At n pc s m) (sp : Space m.data p) (a b : XReg) (off : Nat)
    (l : Slot m.data (p+off) x) (r : Slot m.data (p+off+8) y) (gas : Nat)
    (op : opcode pc = ldp a b off := by rfl)
    (left : AArch64.ordinary a := by decide) (right : AArch64.ordinary b := by decide)
    (small : off < 2^63 := by decide)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) ((s.put a x).put b y) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := loadPair sp small pc a b l r
  unfold ldp at op
  rw [←op] at act
  have kept := (CPU.PreservesUpper.assign m.data a x left.2.2.2.2.1).trans
    (.assign _ b y right.2.2.2.2.1)
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have safe := (h.rep.safe.put left x).put right y
  refine ⟨_,⟨⟨⟨rfl,((data.put a x).put b y).pc _⟩,safe.atPC ?_⟩,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩
  rw [ImageIndex.size];exact next

theorem one (h : At n pc s m) (sp : Space m.data p) (a : XReg) (off : Nat)
    (l : Slot m.data (p+off) x) (gas : Nat)
    (op : opcode pc = ldr a off := by rfl)
    (regOK : AArch64.ordinary a := by decide) (small : off < 2^63 := by decide)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put a x) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  exact h.assign (by rw [op]; exact loadOne sp small pc a l) gas regOK code next (by rw [op];exact nofun)

end GWBasic.Proofs.Text.Expression.Calls
