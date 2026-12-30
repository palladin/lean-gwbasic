import GWBasic.Proofs.Text.Control.Notice

/-! Diagnostics for missing loop and subroutine frames. -/

namespace GWBasic.Proofs.Text.Control.Stack

open AArch64 Interactive
open Interactive.Entry (encoded)
open Interactive.Entry.Extended.Diagnostic

verify_text L.noFor .. L.noFor_4
verify_text L.noFor_136 .. L.noFor_136

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem nextWithoutFor : Signal textpc%L.noFor (encoded "NEXT without FOR") :=
  signal (next := textpc%L.noFor_4) (start := textpc%L.noFor_8)
    (last := textpc%L.noFor_136)
    (fun _ s => more (textstep%L.noFor s)) (fun _ s => more (textstep%L.noFor_4 s))
    (Message.append (b := textpc%L.noFor_72)
      (xs := "NEXT wit".toUTF8.data.toList) (ys := "hout FOR".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.noFor_136 s))

verify_text L.noSub .. L.noSub_4
verify_text L.noSub_168 .. L.noSub_168

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem returnWithoutGoSub : Signal textpc%L.noSub (encoded "RETURN without GOSUB") :=
  signal (next := textpc%L.noSub_4) (start := textpc%L.noSub_8)
    (last := textpc%L.noSub_168)
    (fun _ s => more (textstep%L.noSub s)) (fun _ s => more (textstep%L.noSub_4 s))
    (Message.append (b := textpc%L.noSub_72)
      (xs := "RETURN w".toUTF8.data.toList) (ys := "ithout GOSUB".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.noSub_168 s))

verify_text L.noNext .. L.noNext_4
verify_text L.noNext_136 .. L.noNext_136

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem forWithoutNext : Signal textpc%L.noNext (encoded "FOR without NEXT") :=
  signal (next := textpc%L.noNext_4) (start := textpc%L.noNext_8)
    (last := textpc%L.noNext_136)
    (fun _ s => more (textstep%L.noNext s)) (fun _ s => more (textstep%L.noNext_4 s))
    (Message.append (b := textpc%L.noNext_72)
      (xs := "FOR with".toUTF8.data.toList) (ys := "out NEXT".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.noNext_136 s))

end GWBasic.Proofs.Text.Control.Stack
