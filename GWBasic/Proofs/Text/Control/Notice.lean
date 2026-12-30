import GWBasic.Proofs.Text.Control.Origin

/-! The origin of a report survives a search, even though X10 now
addresses the target record. Only X24 and X12 identify the caller. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared splitGas transfer encoded map_output)
open Interactive.Entry.Extended.Diagnostic
open Interactive.Entry.Flow (output_append)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc : Int64} {gas : Nat}
  {s t : CPU.State} {m : MachineState} {P : Invariant} {loc : Option Nat} {lines : List Spec.Line}

theorem Active.atLocation {sp} (h : Active w env shadow loc lines pc s m sp) : LocationAt s loc := by
  cases h.origin with
  | direct zero => exact .direct zero
  | stored p _ one value => exact .stored one value (h.toLive.recordAt p).small

theorem Signal.showAt {env : Spec.Environment} {sp} {d : Spec.Diagnostic} (code : Signal pc (encoded d.text))
    (plain : d ≠ .syntaxError) (live : Live w env shadow pc s m sp)
    (site : LocationAt s loc) (column : s.get .X13 = 0)
    (pending : Spec.Pending) (enough : 211 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.report .terminal {work:=w,pending} loc d))
      (Console.cycle .terminal gas (.running none m)) := by
  exact code.reportAt {work:=w,pending} (.inl plain) live site (Nat.zero_le _) column enough

theorem Signal.message {sp} {msg : String} (code : Signal pc (encoded msg))
    (h : Active w env shadow loc lines pc s m sp) (pending : Spec.Pending)
    (enough : 148 + 3*(encoded msg).length ≤ gas) :
    Matches (Related P) (Spec.Session.sendError .terminal (env.state w pending) loc env (.message msg))
      (Console.cycle .terminal gas (.running none m)) := by
  have sent := code.showText (P := P) h.toLive h.atLocation env.bound h.column enough
  have bytes : encoded (msg ++ Interactive.Entry.Flow.whereAt loc ++ "\r\n") =
      (encoded msg ++ encoded (Interactive.Entry.Flow.whereAt loc)) ++ [13,10] := by
    rw [Interactive.Entry.encoded_append,Interactive.Entry.encoded_append]
    rfl
  change Matches _ (Spec.Session.lift env
    (Spec.startLine env.column (output (encoded (msg ++ Interactive.Entry.Flow.whereAt loc ++ "\r\n"))
      (Spec.emit "Ok\r\n" (Spec.accept w))))) _
  rw [bytes,output_append,output_append]
  exact sent

verify_text L.illegal .. L.illegal_4
verify_text L.illegal_176 .. L.illegal_176

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem signal_illegal : Signal textpc%L.illegal (encoded "Illegal function call") :=
  signal (next := textpc%L.illegal_4) (start := textpc%L.illegal_8)
    (last := textpc%L.illegal_176)
    (fun _ s => more (textstep%L.illegal s)) (fun _ s => more (textstep%L.illegal_4 s))
    (Message.append (b := textpc%L.illegal_72)
      (xs := "Illegal ".toUTF8.data.toList) (ys := "function call".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.illegal_176 s))

end GWBasic.Proofs.Text.Control
