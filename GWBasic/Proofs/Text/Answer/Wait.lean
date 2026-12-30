import GWBasic.Proofs.Text.Answer.Reentry
import GWBasic.Proofs.Text.Accept

/-! The pending-answer flag remains set across the BL and RET of device_accept. The editor runs in a separate buffer until submission. -/

namespace GWBasic.Proofs.Text.Answer

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols


open GWBasic.Proofs.Text.Reader

verify_text L.lineWait .. L.lineWait
verify_text L.lineWait_8 .. L.lineWait_8
verify_text L.waitForInput_16 .. L.waitForInput_16

structure Parked (s : CPU.State) (m : MachineState) (flag : UInt8) (u : MachineState) : Prop where
  high : CPU.PreservesUpper m.data u.data
  read : High.HasByte u.data 876 flag
  state : ∃ t, Block.Represents t u ∧ Frame (s.write 876 flag) t [.X30]

theorem Parked.nonzero (h : Parked s m flag u) (ne : flag ≠ 0) :
    Mem.loadBytes u.data.dmem 876 1 ≠ some [0] := by
  rw [h.read]
  simp [ne]

private theorem acceptCall (rep : Block.Represents (located pc (s.write 876 flag)) u)
    (high : CPU.PreservesUpper m.data u.data) (read : High.HasByte u.data 876 flag)
    (jump : Block.atInstruction pc (s.write 876 flag) =
      .ok (.internal,located textpc%L.accept (s.write 876 flag)))
    (gas : Nat) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Parked s m flag b ∧
      Console.cycle .terminal (gas+3) (.running none u) = .pure (.next (accept [] b)) := by
  obtain ⟨a,step,first,ka⟩ := Block.single rep plain jump
  obtain ⟨b,call,next,kb⟩ := Block.single first
    (by change (textpc%L.accept : Int64) ≠ ImageIndex.pollPC;decide +kernel) (textstep%L.accept _)
  obtain ⟨c,ret,last,kc⟩ := Block.single next
    (by change (textpc%L.device_accept : Int64) ≠ ImageIndex.pollPC;decide +kernel)
    (textstep%L.device_accept _)
  have f : Frame (s.write 876 flag) ((s.write 876 flag).put .X30 textpc%L.accept_4) [.X30] :=
    Frame.refl.put (by decide)
  refine ⟨c,⟨high.trans (ka.trans (kb.trans kc)),?_,_,last,⟨f.mem,f.reg⟩⟩,?_⟩
  · have eq := last.state.data.mem 876 (by decide)
    have old := rep.state.data.mem 876 (by decide)
    exact eq.trans (old.symm.trans read)
  · rw [Statement.internal_cycle step (gas+2),Block.physical_eq,Block.physical,advance,call]
    dsimp only
    rw [advance,ret]
    rfl

theorem park (off : Int64) (rep : Block.Represents (located pc s) m)
    (addr : s.get reg + BitVec.ofInt 64 off.toInt = 876) (value : CPU.byte (s.get .X0) = flag)
    (jump : Block.atInstruction (pc+4) (s.write 876 flag) =
      .ok (.internal,located textpc%L.accept (s.write 876 flag)))
    (gas : Nat)
    (op : opcode pc = ⟨.W32,.STRB XReg.X0 (Expression.Temps.field off reg)⟩ := by rfl)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel)
    (plain : pc+4 ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ u, Parked s m flag u ∧
      Console.cycle .terminal (gas+4) (.running none m) = .pure (.next (accept [] u)) := by
  have data : CPU.DataRep s m.data := rep.state.data.pc s.pc
  have run := Expression.Temps.storeByte (pc:=pc) (r:=.X0) (off:=off) (base:=reg) (p:=876)
    data addr value ⟨_,data.mem _ (by decide)⟩
  rw [←op] at run
  have eq := Zero.internal (gas+3) rep run bound (by rw [op];exact nofun)
  have next := Zero.represents (dst:=pc+4) rep (data.write 876 flag) rfl valid
  rw [eq]
  exact acceptCall next (Heap.upper (p:=876) (bs:=[flag]) _ (by change 876+1 ≤ 65536;decide))
    (High.getByte ..) jump gas plain

theorem lineWait (h : Active w env shadow loc lines textpc%L.lineWait s m) (gas : Nat) :
    ∃ y u, Frame s y [.X0] ∧ Active w env shadow loc lines textpc%L.lineWait_4 y u ∧
      CPU.PreservesUpper m.data u.data ∧ ∃ a, Parked y u 2 a ∧
      Console.cycle .terminal (gas+5) (.running none m) = .pure (.next (accept [] a)) := by
  have fr : Frame s (s.put .X0 2) [.X0] := Frame.refl.put (by decide)
  obtain ⟨u,hu,high,eq⟩ := h.advance fr (textstep%L.lineWait _) (gas+4)
  refine ⟨_,_,fr,hu,high,?_⟩
  rw [eq]
  exact park 876 (reg:=.X25) hu.here.rep (by
    rw [show (s.put .X0 2).get .X25 = 0 from hu.here.rep.safe.base];rfl)
    (by rw [get_put,ite_eq_left rfl];rfl) (textstep%L.lineWait_8 _) gas

end GWBasic.Proofs.Text.Answer
