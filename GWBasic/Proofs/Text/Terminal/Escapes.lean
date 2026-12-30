import GWBasic.Proofs.Text.Terminal.Digits

/-! Literal ANSI sequences and the individual instructions between them, taken from the quoted LOCATE routine. -/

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


verify_text L.locateCommand .. L.checkColumn_8
verify_text L.checkColumn_12 .. L.checkRow_16
verify_text L.checkRow_36 .. L.checkRow_48
verify_text L.checkRow_60 .. L.checkRow_64
verify_text L.checkRow_76 .. L.checkRow_76
verify_text L.rowOnly_8 .. L.onlyColumn_4
verify_text L.onlyColumn_24 .. L.onlyColumn_28
verify_text L.cursorShape .. L.visibility_8
verify_text L.visibility_60 .. L.visibility_60
verify_text L.invisible_48 .. L.invisible_48
verify_text L.textWidth_4 .. L.widthSet

theorem rowOpen : Message textpc%L.checkRow_20 textpc%L.checkRow_36 (encoded "\x1b[") := by emit_text_bytes
theorem separator : Message textpc%L.checkRow_52 textpc%L.checkRow_60 (encoded ";") := by emit_text_bytes
theorem bothClose : Message textpc%L.checkRow_68 textpc%L.checkRow_76 (encoded "H") := by emit_text_bytes
theorem rowClose : Message textpc%L.rowOnly textpc%L.rowOnly_8 (encoded "d") := by emit_text_bytes
theorem colOpen : Message textpc%L.onlyColumn_8 textpc%L.onlyColumn_24 (encoded "\x1b[") := by emit_text_bytes
theorem colClose : Message textpc%L.onlyColumn_32 textpc%L.cursorShape (encoded "G") := by emit_text_bytes
theorem showCursor : Message textpc%L.visibility_12 textpc%L.visibility_60 (encoded "\x1b[?25h") := by
  emit_text_bytes
theorem hideCursor : Message textpc%L.invisible textpc%L.invisible_48 (encoded "\x1b[?25l") := by
  emit_text_bytes

end GWBasic.Proofs.Text.Terminal
