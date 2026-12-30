import GWBasic.Proofs.Text.Terminal.Path
import GWBasic.Proofs.Text.Screen.Page

/-! An unsigned control parameter returns to its caller after exactly the measured number of digits. -/

namespace GWBasic.Proofs.Text.Terminal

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
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)


open Interactive.Entry.Display.Extended (digits16 measure writeDigit)

verify_text L.unsigned .. L.unsigned_8

theorem unsigned (small : i ≤ 65535) (value : s.get .X16 = .ofNat 64 i) (dst : Int64) :
    ∃ k t, k ≤ 76 ∧ Frame s t unsignedRegs ∧
      exec k textpc%L.unsigned (s.put .X30 dst.toUInt64.toBitVec) =
        output (encoded (toString i)) (exec 0 dst t) := by
  obtain ⟨k,le,width⟩ := digits16 small
  let a := s.put .X30 dst.toUInt64.toBitVec
  let b := (a.put .X28 (a.get .X30)).put .X30 textpc%L.unsigned_8
  have fr : Frame s b [.X28,.X30] := by unfold b a;keep_registers
  obtain ⟨c,measured,keep,_,power⟩ := measure small width le ((fr.reg _ (by decide)).trans value)
    (0+1+9*(k+1)+1)
  have link : CPU.returnPC b .X30 = textpc%L.unsigned_8 := by
    unfold b CPU.returnPC;rw [get_put,ite_eq_left rfl];rfl
  rw [link] at measured
  obtain ⟨t,printed,endFrame⟩ := writeDigit 0 small le
    ((keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans value)) power
  have back : CPU.returnPC c .X28 = dst := by
    rw [CPU.returnPC,keep.reg _ (by decide)]
    simp [b,a,get_put]
  rw [back,←width.bytes] at printed
  refine ⟨0+1+9*(k+1)+1+7+5*k+2,t,by omega,
    ((fr.weaken (by decide)).trans (keep.weaken (by decide))).trans (endFrame.weaken (by decide)),?_⟩
  exact (more (textstep%L.unsigned _)).trans ((more (textstep%L.unsigned_4 _)).trans
    (measured.trans ((more (textstep%L.unsigned_8 _)).trans printed)))

namespace Ending

theorem literal (h : Ending w env shadow r loc lines last xs pc s m)
    (msg : Message pc dst bs) (gas : Nat) :
    ∃ t b, Frame s t [.X0,.X30] ∧ Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+(0+3*bs.length)) (.running none m) =
        output bs (Console.cycle .terminal gas (.running none b)) := by
  obtain ⟨t,fr,path⟩ := msg.frame s 0
  obtain ⟨b,next,run⟩ := Screen.emitAt h.active fr path gas
  exact ⟨t,b,fr,h.move fr next,run⟩

theorem number (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 65535) (value : s.get .X16 = .ofNat 64 i)
    (call : Block.atInstruction pc s = .ok (.internal,located textpc%L.unsigned
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Frame s t unsignedRegs ∧ Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+77) (.running none m) =
        output (encoded (toString i)) (Console.cycle .terminal g (.running none b)) := by
  obtain ⟨k,t,le,fr,path⟩ := unsigned small value dst
  have run := (more (gas:=k) call plain).trans path
  obtain ⟨b,rep,kept,_,same⟩ := Block.append (region:=region) (g:=k+1)
    (dst:=located dst t) (bs:=encoded (toString i)) h.active.here.rep run (gas+77-(k+1))
  rw [Nat.sub_add_cancel (by omega)] at same
  exact ⟨gas+77-(k+1),t,b,by omega,fr,h.move fr (h.active.keep fr (h.active.toLive.move fr rep kept)),same⟩

end Ending

end GWBasic.Proofs.Text.Terminal
