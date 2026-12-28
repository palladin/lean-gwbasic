import GWBasic.AArch64.Keyboard.Code
import GWBasic.AArch64.Interpreter.Code

def main (args : List String) : IO Unit := do
  IO.println ".text"
  match args with
  | [] => IO.println (Kraken.AArch64.print GWBasic.AArch64.Interpreter.code)
  | ["--editor"] => IO.println (Kraken.AArch64.print GWBasic.AArch64.Keyboard.code)
  | _ => throw <| IO.userError "Usage: lake exe assembly [--editor]"
