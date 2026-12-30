import GWBasic.Proofs.Text.Terminal.Escapes
import GWBasic.Proofs.Text.Terminal.Optional

/-! LOCATE changes cursor visibility only when the third field is present. -/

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
variable {col row vis : Option Nat}


def cursorText (vis : Option Nat) : String :=
  match vis with
  | none => ""
  | some i => if i == 0 then "\x1b[?25l" else "\x1b[?25h"

theorem visible (h : Ending w env shadow r loc lines last xs textpc%L.visibility s m)
    (small : Small vis) (eq : s.get .X7 = .ofNat 64 (code vis)) (enough : 1400022 ≤ gas) :
    Matches (Related P) (output (encoded (cursorText vis)) (success w env pending loc lines xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional small eq (textstep%L.visibility _)
    (fun t => textstep%L.visibility_4 t) k
  rw [run]
  cases vis with
  | none => exact next.resume (by omega)
  | some i =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨j,rfl⟩ := splitGas k 1
    obtain ⟨b,write,path⟩ := next.step (rs:=[]) .refl (textstep%L.visibility_8 _) j
    rw [get_compared] at write
    have test := zero (i:=i) (by have := small _ rfl;omega) eq
    obtain ⟨g,rfl⟩ := splitGas j 18
    rw [path,cursorText]
    by_cases v : i = 0
    · rw [ite_eq_left (test.mpr v)] at write
      rw [ite_eq_left (beq_iff_eq.mpr v)]
      obtain ⟨t,c,_,last,actual⟩ := write.literal hideCursor g
      erw [actual]
      exact output_match _ (last.jump (textstep%L.invisible_48 _) (by omega))
    · rw [ite_eq_right (mt test.mp v)] at write
      rw [ite_eq_right (mt beq_iff_eq.mp v)]
      obtain ⟨t,c,_,last,actual⟩ := write.literal showCursor g
      erw [actual]
      exact output_match _ (last.jump (textstep%L.visibility_60 _) (by omega))

end GWBasic.Proofs.Text.Terminal
