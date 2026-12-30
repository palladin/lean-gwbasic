import GWBasic.Proofs.Text.WordSteps
import GWBasic.Proofs.Text.Prompt

/-! The text interpreter discards the name table and the default variable types
and DEF SEG setting in addition to clearing the scalar banks. -/

namespace GWBasic.Proofs.Text.Zero

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Slots (d : MachineData) : Prop where
  names : Mapped d 65952
  segment : Mapped d 65976

structure Empty (d : MachineData) : Prop where
  names : Mem.loadBytes d.dmem 65952 8 = some bytes
  segment : Mem.loadBytes d.dmem 65976 8 = some bytes

variable {s : CPU.State} {u : MachineState} {d e : MachineData}

theorem Empty.slots (h : Empty d) : Slots d := ⟨⟨_,h.names⟩, ⟨_,h.segment⟩⟩

theorem Empty.keep (h : Empty d) (k : CPU.PreservesUpper d e) : Empty e :=
  ⟨(k.memory _ _ (by decide) (by decide)).trans h.names,
   (k.memory _ _ (by decide) (by decide)).trans h.segment⟩

theorem Slots.keep (h : Slots d) (k : CPU.PreservesUpper d e) : Slots e := by
  constructor <;> unfold Mapped <;> rw [k.memory _ _ (by decide) (by decide)]
  · exact h.names
  · exact h.segment

theorem Slots.preserved {v m} (h : Slots u.data) (k : Preserved s u v m) :
    Slots m.data := by
  constructor <;> unfold Mapped <;> rw [k.high _ _ (by decide) (by decide) (by decide)]
  · exact h.names
  · exact h.segment

def machine (d : MachineData) : MachineData :=
  pair (pair {word (word d 65952) 65976 with regs.X27 := 912} 912) 928

def cpu (s : CPU.State) : CPU.State :=
  mirrorPair (mirrorPair ((mirror (mirror s 65952) 65976).put .X27 912) 912) 928

theorem reset (rep : Block.Represents (located textpc%L.clearVariables s) u)
    (base : u.data.regs.X26 = 65536) (slots : Slots u.data) (gas : Nat) :
    Block.Represents (located textpc%L.clearVariables_20 (cpu s))
      ⟨machine u.data,textpc%L.clearVariables_20⟩ ∧
    Console.cycle .terminal (gas+5) (.running none u) =
    Console.cycle .terminal gas (.running none ⟨machine u.data,textpc%L.clearVariables_20⟩) := by
  have data0 : CPU.DataRep s u.data := rep.state.data.pc s.pc
  have data1 := data data0 65952
  have data2 := data data1 65976
  have data3 := data2.put .X27 912
  have data4 := data (data data3 912) 920
  have data5 := data (data data4 928) 936
  have first := represents (dst := textpc%L.clearVariables_4) rep data1 rfl
  have second := represents (dst := textpc%L.clearVariables_8) first data2 rfl
  have third : Block.Represents
      (located textpc%L.clearVariables_12 ((mirror (mirror s 65952) 65976).put .X27 912))
      ⟨{word (word u.data 65952) 65976 with regs.X27 := 912},textpc%L.clearVariables_12⟩ := by
    refine ⟨⟨rfl, data3.pc _⟩, ?_⟩
    apply CPU.Safe.atPC (second.safe.addr 912)
    rw [ImageIndex.size]; decide +kernel
  have fourth := represents (dst := textpc%L.clearVariables_16) third data4 rfl
  have fifth := represents (dst := textpc%L.clearVariables_20) fourth data5 rfl
  have ok : Mapped (word u.data 65952) 65976 := by
    unfold Mapped
    rw [apart _ _ (by decide) (by decide) (by decide)]
    exact slots.segment
  have zero : u.data.regs.X25 = 0 := by
    have eq := (data0.vars .X25).trans rep.safe.base
    exact UInt64.toBitVec_inj.mp eq
  refine ⟨fifth, ?_⟩
  exact (internal (gas+4) rep (store416 base slots.names)).trans <|
    (internal (gas+3) first (store440 base ok)).trans <|
    (internal (gas+2) second (addr zero)).trans <|
    (internal (gas+1) third (stp0 rfl data3)).trans <|
      internal gas fourth (stp16 rfl data4)

end GWBasic.Proofs.Text.Zero
