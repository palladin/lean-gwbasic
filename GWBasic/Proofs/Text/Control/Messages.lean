import GWBasic.Proofs.Text.Control.Notice

/-! The additional text-mode diagnostics use the same path through
location, end-of-line, Ok and the keyboard editor. -/

namespace GWBasic.Proofs.Text.Control.Messages

open AArch64 Interactive
open Interactive.Entry (encoded)
open Interactive.Entry.Extended.Diagnostic

verify_text L.badFileNumber .. L.badFileNumber_4
verify_text L.badFileNumber_128 .. L.badFileNumber_128

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem badFileNumber : Signal textpc%L.badFileNumber (encoded "Bad file number") :=
  signal (next := textpc%L.badFileNumber_4) (start := textpc%L.badFileNumber_8)
    (last := textpc%L.badFileNumber_128)
    (fun _ s => more (textstep%L.badFileNumber s)) (fun _ s => more (textstep%L.badFileNumber_4 s))
    (Message.append (b := textpc%L.badFileNumber_72)
      (xs := "Bad file".toUTF8.data.toList) (ys := " number".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.badFileNumber_128 s))

verify_text L.longString .. L.longString_4
verify_text L.longString_128 .. L.longString_128

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem longString : Signal textpc%L.longString (encoded "String too long") :=
  signal (next := textpc%L.longString_4) (start := textpc%L.longString_8)
    (last := textpc%L.longString_128)
    (fun _ s => more (textstep%L.longString s)) (fun _ s => more (textstep%L.longString_4 s))
    (Message.append (b := textpc%L.longString_64)
      (xs := "String ".toUTF8.data.toList) (ys := "too long".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.longString_128 s))

verify_text L.badSubscript .. L.badSubscript_4
verify_text L.badSubscript_184 .. L.badSubscript_184

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem badSubscript : Signal textpc%L.badSubscript (encoded "Subscript out of range") :=
  signal (next := textpc%L.badSubscript_4) (start := textpc%L.badSubscript_8)
    (last := textpc%L.badSubscript_184)
    (fun _ s => more (textstep%L.badSubscript s)) (fun _ s => more (textstep%L.badSubscript_4 s))
    (Message.append (b := textpc%L.badSubscript_88)
      (xs := "Subscript ".toUTF8.data.toList) (ys := "out of range".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.badSubscript_184 s))

verify_text L.duplicateName .. L.duplicateName_4
verify_text L.duplicateName_168 .. L.duplicateName_168

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
theorem duplicateName : Signal textpc%L.duplicateName (encoded "Duplicate Definition") :=
  signal (next := textpc%L.duplicateName_4) (start := textpc%L.duplicateName_8)
    (last := textpc%L.duplicateName_168)
    (fun _ s => more (textstep%L.duplicateName s)) (fun _ s => more (textstep%L.duplicateName_4 s))
    (Message.append (b := textpc%L.duplicateName_88)
      (xs := "Duplicate ".toUTF8.data.toList) (ys := "Definition".toUTF8.data.toList)
      (by emit_text_bytes) (by emit_text_bytes))
    (fun _ s => more (textstep%L.duplicateName_168 s))

end GWBasic.Proofs.Text.Control.Messages
