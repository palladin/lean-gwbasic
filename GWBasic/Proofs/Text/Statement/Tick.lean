import GWBasic.Proofs.Text.Statement.Error
import GWBasic.Proofs.Text.Statement.New

/-! A statement poll is an observable effect. A normal reply resumes
after the BL. A break transfers to byte offset 4 with the same data. -/

namespace GWBasic.Proofs.Text.Statement

open Core AArch64 Interactive
open Interactive.Entry (located Frame Context get_put splitGas)
open Kraken.AArch64 (MachineState)

verify_text L.nextStatement .. L.nextStatement_4
verify_text L.device_tick .. L.device_tick
verify_text L.Linterrupt .. L.Linterrupt

def interrupt (m : MachineState) := {m with pc := offset 1}

def checked (m : MachineState) : Cycle State :=
  .impure .checkBreak fun answer =>
    .pure (.next (.running none (if answer then interrupt m else m)))

variable {s t : CPU.State} {m u : MachineState} {pc : Int64} {gas : Nat}

theorem tick (rep : Block.Represents (located textpc%L.nextStatement s) m)
    (enough : 2 ≤ gas) :
    ∃ t u, Frame s t [.X30] ∧ Block.Represents (located textpc%L.nextStatement_4 t) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = checked u := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,call,called,first⟩ := Block.single rep
    (by change (textpc%L.nextStatement : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.nextStatement s)
  let v := s.put .X30 textpc%L.nextStatement_4
  have link : CPU.returnPC v .X30 = textpc%L.nextStatement_4 := by
    rw [CPU.returnPC]; unfold v; rw [get_put,ite_eq_left rfl]; rfl
  have step := textstep%L.device_tick v
  rw [link] at step
  obtain ⟨b,ret,atReturn,last⟩ := Block.single called
    (by change (textpc%L.device_tick : Int64) ≠ ImageIndex.pollPC; decide +kernel) step
  refine ⟨v,b,Frame.refl.put (by decide),atReturn,first.trans last,?_⟩
  rw [internal_cycle call (k+1),Block.physical_eq,Block.physical,advance,ret]
  rfl

theorem interrupted (rep : Block.Represents (located pc s) m) :
    Block.Represents (located textpc%L.Linterrupt s) (interrupt m) := by
  refine ⟨⟨rfl,rep.state.data.pc _⟩,rep.safe.atPC ?_⟩
  rw [ImageIndex.size]
  decide +kernel

theorem resume (rep : Block.Represents (located textpc%L.nextStatement_4 s) m)
    (gas : Nat) :
    ∃ u, Block.Represents (located textpc%L.statement s) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,jump,here,kept⟩ := Block.single rep
    (by change (textpc%L.nextStatement_4 : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.nextStatement_4 s)
  exact ⟨a,here,kept,internal_cycle jump gas⟩

theorem on_break (rep : Block.Represents (located textpc%L.Linterrupt s) m)
    (gas : Nat) :
    ∃ u, Block.Represents (located textpc%L.break s) u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,jump,here,kept⟩ := Block.single rep
    (by change (textpc%L.Linterrupt : Int64) ≠ ImageIndex.pollPC; decide +kernel)
    (textstep%L.Linterrupt s)
  exact ⟨a,here,kept,internal_cycle jump gas⟩

end GWBasic.Proofs.Text.Statement
