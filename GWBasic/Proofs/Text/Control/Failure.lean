import GWBasic.Proofs.Text.Control.StackErrors

/-! Ordinary errors print the diagnostic and the current line if
present. Syntax errors additionally enter the correction editor. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (encoded)
open Interactive.Entry.Extended.Diagnostic
open Kraken.AArch64 (MachineState)

verify_text L.missing .. L.missing_4
verify_text L.missing_128 .. L.missing_128

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem signal_missing : Signal textpc%L.missing (encoded "Missing operand") :=
  signal (next := textpc%L.missing_4) (start := textpc%L.missing_8)
    (last := textpc%L.missing_128)
    (fun _ s => more (textstep%L.missing s)) (fun _ s => more (textstep%L.missing_4 s))
    (Message.append (b := textpc%L.missing_72)
      (xs := "Missing ".toUTF8.data.toList) (ys := "operand".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.missing_128 s))

verify_text L.typeMismatch .. L.typeMismatch_4
verify_text L.typeMismatch_112 .. L.typeMismatch_112

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem signal_typeMismatch : Signal textpc%L.typeMismatch (encoded "Type mismatch") :=
  signal (next := textpc%L.typeMismatch_4) (start := textpc%L.typeMismatch_8)
    (last := textpc%L.typeMismatch_112)
    (fun _ s => more (textstep%L.typeMismatch s)) (fun _ s => more (textstep%L.typeMismatch_4 s))
    (Message.append (b := textpc%L.typeMismatch_48)
      (xs := "Type ".toUTF8.data.toList) (ys := "mismatch".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.typeMismatch_112 s))

verify_text L.overflow .. L.overflow_4
verify_text L.overflow_72 .. L.overflow_72

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem signal_overflow : Signal textpc%L.overflow (encoded "Overflow") :=
  signal (next := textpc%L.overflow_4) (start := textpc%L.overflow_8)
    (last := textpc%L.overflow_72)
    (fun _ s => more (textstep%L.overflow s)) (fun _ s => more (textstep%L.overflow_4 s))
    (by emit_text_bytes)
    (fun _ s => more (textstep%L.overflow_72 s))

theorem signal_memoryError : Signal textpc%L.memoryError (encoded "Out of memory") :=
  signal (next := textpc%L.memoryError_4) (start := textpc%L.memoryError_8)
    (last := textpc%L.memoryError_112)
    (fun _ s => more (textstep%L.memoryError s)) (fun _ s => more (textstep%L.memoryError_4 s))
    memoryError_message
    (fun _ s => more (textstep%L.memoryError_112 s))

def failure : Spec.Diagnostic → Int64
  | .syntaxError => textpc%L.syntax
  | .missing => textpc%L.missing
  | .undefinedLine => textpc%L.undefinedLine
  | .illegal => textpc%L.illegal
  | .typeMismatch => textpc%L.typeMismatch
  | .memory => textpc%L.memoryError
  | .overflow => textpc%L.overflow
  | .stopped => textpc%L.break
  | .file => textpc%L.fileError
  | .returnWithoutGoSub => textpc%L.noSub
  | .forWithoutNext => textpc%L.noNext
  | .nextWithoutFor => textpc%L.noFor

theorem signalOf {d : Spec.Diagnostic} (plain : d ≠ .syntaxError) :
    Signal (failure d) (encoded d.text) := by
  cases d with
  | syntaxError => contradiction
  | missing => exact signal_missing
  | undefinedLine => exact signal_undefined
  | illegal => exact signal_illegal
  | typeMismatch => exact signal_typeMismatch
  | memory => exact signal_memoryError
  | overflow => exact signal_overflow
  | stopped => exact signal_break
  | file => exact signal_file
  | returnWithoutGoSub => exact Stack.returnWithoutGoSub
  | forWithoutNext => exact Stack.forWithoutNext
  | nextWithoutFor => exact Stack.nextWithoutFor

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {P : Invariant} {gas : Nat}

theorem Active.fail {sp} (repair : Correction P) (d : Spec.Diagnostic)
    (h : Active w env shadow loc lines (failure d) s m sp)
    (pending : Spec.Pending) (enough : 2000000 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env (Spec.report .terminal (env.state w pending) loc d))
      (Console.cycle .terminal gas (.running none m)) := by
  by_cases plain : d = .syntaxError
  · subst d
    exact h.syntaxError repair pending enough
  exact (signalOf plain).reportAt (env.state w pending) (.inl plain) h.toLive h.atLocation env.bound h.column (by omega)

end GWBasic.Proofs.Text.Control
