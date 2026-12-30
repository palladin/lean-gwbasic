import GWBasic.Proofs.Text.Expression.Calls.Load

/-! Reload the saved expression and subroutine links. Their safety follows from the caller at the time of the save. -/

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


private theorem get (s : CPU.State) (pc : Int64) (r : XReg) :
    (located pc s).get r = s.get r := rfl

def Link (x : Word) : Prop :=
  addressOK ImageIndex.code.code.size (Int64.ofUInt64 (UInt64.ofBitVec x))

theorem links (h : At n pc s m) (sp : Space m.data p) (off : Nat)
    (l : Slot m.data (p+off) x) (r : Slot m.data (p+off+8) y)
    (hx : Link x) (hy : Link y) (gas : Nat)
    (op : opcode pc = ldp .X28 .X30 off := by rfl)
    (small : off < 2^63 := by decide)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) ((s.put .X28 x).put .X30 y) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := loadPair sp small pc .X28 .X30 l r
  unfold ldp at op
  rw [←op] at act
  have kept := (CPU.PreservesUpper.assign m.data .X28 x (by decide)).trans
    (.assign _ .X30 y (by decide))
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  refine ⟨_,⟨⟨⟨rfl,((data.put .X28 x).put .X30 y).pc _⟩,
    ⟨?_,?_,?_,?_,?_⟩⟩,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩
  · rw [ImageIndex.size];exact next
  · simpa [get,Link,CPU.returnPC,get_put] using hy
  · simpa [get,Link,CPU.returnPC,get_put] using hx
  · simpa [get,get_put] using h.rep.safe.base
  · simpa [get,get_put] using h.rep.safe.scratch

theorem link (h : At n pc s m) (sp : Space m.data p)
    (l : Slot m.data p x) (hx : Link x) (gas : Nat)
    (op : opcode pc = ldr .X30 0 := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ u, At n (pc+4) (s.put .X30 x) u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act := loadOne (off := 0) sp (by decide) pc .X30 l
  unfold ldr at op
  rw [←op] at act
  have kept := CPU.PreservesUpper.assign m.data .X30 x (by decide)
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  refine ⟨_,⟨⟨⟨rfl,(data.put .X30 x).pc _⟩,
    ⟨?_,?_,?_,?_,?_⟩⟩,h.area.upper kept⟩,kept,
    Zero.internal gas h.rep act code (by rw [op];exact nofun)⟩
  · rw [ImageIndex.size];exact next
  · simpa [get,Link,CPU.returnPC,get_put] using hx
  · simpa [get,Link,CPU.returnPC,get_put] using h.rep.safe.link
  · simpa [get,get_put] using h.rep.safe.base
  · simpa [get,get_put] using h.rep.safe.scratch

end GWBasic.Proofs.Text.Expression.Calls
