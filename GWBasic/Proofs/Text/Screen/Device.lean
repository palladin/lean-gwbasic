import GWBasic.Proofs.Text.Screen.Memory
import GWBasic.Proofs.Text.Message
import GWBasic.Proofs.Text.Statement.New

/-! With a visible function-key bar, clearPage uses the clear-screen
device. With the bar hidden it sends the terminal escape sequence. -/

namespace GWBasic.Proofs.Text.Screen

open Core AArch64 Interactive ImageIndex
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {d : MachineData} {s : CPU.State} {m : MachineState} {onBar : Bool} {gas : Nat}

open Interactive.Entry (Frame get_put)
open Interactive.Entry.Extended.Diagnostic

verify_text L.clearPage .. L.clearPage
verify_text L.clearPage_12 .. L.clearPage_16
verify_text L.clearWithoutBar_56 .. L.clearWithoutBar_56
verify_text L.device_clear .. L.device_clear
verify_text L.hideBar_4 .. L.hideBar_4
verify_text L.keyCommand_28 .. L.keyCommand_28
verify_text L.clearText .. L.clearText

theorem select (rep : Block.Represents (located textpc%L.clearPage_4 s) m)
    (base : m.data.regs.X26 = 65536)
    (slot : Mem.loadBytes m.data.dmem 65968 8 = some ((flag onBar).toBytes 8)) (gas : Nat) :
    ∃ b, Block.Represents (located (clearAt onBar) (s.put .X0 (flag onBar))) b ∧
      CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  let t := s.put .X0 (flag onBar)
  let d := loaded m.data onBar
  let a : MachineState := ⟨d,textpc%L.clearPage_8⟩
  have data : CPU.DataRep t d := ((rep.state.data.pc s.pc).put .X0 (flag onBar))
  have safe := rep.safe.put (r := .X0) (by decide) (flag onBar)
  have read : Block.Represents (located textpc%L.clearPage_8 t) a := by
    refine ⟨⟨rfl,data.pc _⟩,safe.atPC ?_⟩
    rw [size];decide +kernel
  have last : Block.Represents (located (clearAt onBar) t) ⟨d,clearAt onBar⟩ := by
    refine ⟨⟨rfl,data.pc _⟩,safe.atPC ?_⟩
    rw [size];cases onBar <;> decide +kernel
  have init := Zero.internal (gas+1) rep (load base slot)
  have endStep := Zero.internal gas read (branch m.data onBar)
  exact ⟨_,last,⟨rfl,rfl,fun _ _ _ _ => rfl⟩,init.trans endStep⟩

abbrev regs : List XReg := [.X0,.X30]

theorem visible (rep : Block.Represents (located textpc%L.clearPage_12 s) m) (gas : Nat) :
    ∃ t b, Frame s t regs ∧ Block.Represents (located textpc%L.afterStatement t) b ∧
      CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+3) (.running none m) =
        clear (Console.cycle .terminal gas (.running none b)) := by
  obtain ⟨a,call,called,first⟩ := Block.single rep
    (by change (textpc%L.clearPage_12 : Int64) ≠ pollPC;decide +kernel)
    (textstep%L.clearPage_12 s)
  let t := s.put .X30 textpc%L.clearPage_16
  have link : CPU.returnPC t .X30 = textpc%L.clearPage_16 := by
    rw [CPU.returnPC];unfold t;rw [get_put,ite_eq_left rfl];rfl
  have step := textstep%L.device_clear t
  rw [link] at step
  obtain ⟨b,ret,atReturn,second⟩ := Block.single called
    (by change (textpc%L.device_clear : Int64) ≠ pollPC;decide +kernel) step
  obtain ⟨u,jump,last,third⟩ := Block.single atReturn
    (by change (textpc%L.clearPage_16 : Int64) ≠ pollPC;decide +kernel)
    (textstep%L.clearPage_16 t)
  refine ⟨t,u,Frame.refl.put (by decide),last,first.trans (second.trans third),?_⟩
  rw [Statement.internal_cycle call (gas+2),Block.physical_eq,Block.physical,advance,ret]
  change Freer.impure .clearScreen (fun _ => Block.physical (gas+1) b) = _
  rw [clear,Block.physical_eq]
  congr 1
  funext
  rw [Block.physical,advance,jump]
  rfl

theorem hide_message : Message textpc%L.hideBar_12 textpc%L.clearPage
    "\x1b[r".toUTF8.data.toList := by emit_text_bytes

theorem clear_message : Message textpc%L.clearWithoutBar textpc%L.clearWithoutBar_56
    "\x1b[2J\x1b[H".toUTF8.data.toList := by emit_text_bytes

end GWBasic.Proofs.Text.Screen
