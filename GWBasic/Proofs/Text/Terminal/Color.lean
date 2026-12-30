import GWBasic.Proofs.Text.Terminal.Foreground

/-! Dispatch the blink attribute before painting the foreground. An invalid background leaves the foreground output observable. -/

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
open Spec.Text (colorCode)
variable {fg bg : Option Nat} {base : Nat}


def blink (i : Nat) := if i ≥ 16 then "\x1b[5;" else "\x1b[25;"

def colorResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (fg bg : Option Nat) :=
  match fg with
  | none => backgroundResult w env pending loc lines xs bg
  | some i =>
    if i < 32 then output (encoded (blink i ++ paintText (colorBase i) i))
      (backgroundResult w env pending loc lines xs bg)
    else failure w env pending loc

theorem blinkMode (h : Ending w env shadow r loc lines last xs textpc%L.colorCommand_16 s m)
    (small : i < 32) (value : s.get .X3 = .ofNat 64 i)
    (limit : Small bg) (back : s.get .X5 = .ofNat 64 (code bg))
    (enough : 1400213 ≤ gas) :
    Matches (Related P) (colorResult w env pending loc lines xs (some i) bg)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.threshold (by omega) value 16 (by decide)
    (textstep%L.colorCommand_16 _) (fun t => textstep%L.colorCommand_20 t) k
  rw [run,colorResult,ite_eq_left small,encoded_append,output_append,blink]
  have fr : Frame s (compared s .X3 16) [.X0,.X30] := Frame.refl.cmp
  by_cases high : 16 ≤ i
  · rw [ite_eq_left high] at next
    rw [ite_eq_left high]
    obtain ⟨g,rfl⟩ := splitGas k 12
    obtain ⟨t,b,f,after,out⟩ := next.literal blinking g
    erw [out]
    exact output_match _ (foreground after small (((fr.trans f).reg _ (by decide)).trans value)
      limit (((fr.trans f).reg _ (by decide)).trans back) (by omega))
  · rw [ite_eq_right high] at next
    rw [ite_eq_right high]
    obtain ⟨g,rfl⟩ := splitGas k 16
    obtain ⟨t,b,f,after,out⟩ := next.literal steady (g+1)
    obtain ⟨c,last,jump⟩ := after.step (rs:=[]) .refl (textstep%L.colorCommand_64 _) g
    erw [out,jump]
    exact output_match _ (foreground last small (((fr.trans f).reg _ (by decide)).trans value)
      limit (((fr.trans f).reg _ (by decide)).trans back) (by omega))

theorem color (h : Ending w env shadow r loc lines last xs textpc%L.colorCommand s m)
    (buf : Loaded s vs) (enough : 1400217 ≤ gas) :
    Matches (Related P) (colorResult w env pending loc lines xs (field vs 0) (field vs 1))
      (Console.cycle .terminal gas (.running none m)) := by
  have small := buf.small 0
  have value := buf.first
  generalize field vs 0 = fg at small value ⊢
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional small value (textstep%L.colorCommand _)
    (fun t => textstep%L.colorCommand_4 t) k
  rw [run]
  cases fg with
  | none => exact background next (buf.small 1) buf.second (by omega)
  | some i =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 2
    have param : (compared s .X3 256).get .X3 = .ofNat 64 i := value
    obtain ⟨b,ha,path⟩ := next.threshold (i:=i) small.le param 32 (by decide)
      (textstep%L.colorCommand_8 _) (fun t => textstep%L.colorCommand_12 t) g
    rw [path]
    by_cases valid : i < 32
    · rw [ite_eq_right (by omega)] at ha
      exact blinkMode ha valid value (buf.small 1) buf.second (by omega)
    · rw [ite_eq_left (by omega)] at ha
      rw [colorResult,ite_eq_right valid]
      exact ha.illegal (by omega)

end GWBasic.Proofs.Text.Terminal
