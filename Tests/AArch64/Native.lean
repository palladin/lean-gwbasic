import GWBasic.AArch64.Native.Assembly

namespace GWBasic.Tests

-- Splicing the device handlers leaves the model editor intact.
private def editor := Kraken.AArch64.print AArch64.Keyboard.nativeCode
#guard editor.contains "bl put_byte" && editor.contains "put_byte:\nb _put_byte"
#guard editor.contains "bl read_key" && editor.contains "read_key:\nb _read_key"
#guard editor.contains "clear_screen:\nb _clear_screen"
#guard (Kraken.AArch64.print AArch64.Keyboard.code).contains "put_byte:\nret"

-- Splice at the device labels. No post-processing of the instruction stream.
private def command := Kraken.AArch64.print AArch64.Interpreter.textCode
private def nativeCommand := Kraken.AArch64.print AArch64.Interpreter.nativeTextCode
#guard (command.splitOn "device_put:").head? == (nativeCommand.splitOn "device_put:").head?
#guard command.contains "bl device_put" && command.contains "device_put:\nret"
#guard command.contains "bl device_inkey" && command.contains "device_inkey:\nret"
#guard nativeCommand.contains "device_inkey:\nb host_inkey"
#guard nativeCommand.contains "device_put:\nb host_put"
#guard nativeCommand.contains "device_tick:\nb host_tick"
#guard nativeCommand.contains "device_accept:\nb Laccept"
#guard nativeCommand.contains "device_close:\nb Lclose"
#guard AArch64.Native.source.contains "_main:" && AArch64.Native.source.contains "bl _write"
#guard AArch64.Native.source.contains "bl _read" && AArch64.Native.source.contains "bl _tcsetattr"
#guard AArch64.Native.source.contains "_gwbasic:" && AArch64.Native.source.contains "b Lsubmit"
#guard !(AArch64.Native.source.contains "blr ") && !(AArch64.Native.source.contains "\nnop\n")

-- X26 is the fixed device base. X18 and X29 are reserved for Darwin and frames.
#guard !command.contains "mov x26," && !command.contains "mov w26,"
#guard !command.contains "x18" && !command.contains "x29"

end GWBasic.Tests
