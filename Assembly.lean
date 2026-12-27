import GWBasic.AArch64.Code
import GWBasic.Session.AArch64.Input.Code
import GWBasic.Session.AArch64.Command.Code

def main (args : List String) : IO Unit := do
  IO.println ".text"
  match args with
  | [] => IO.println (Kraken.AArch64.print GWBasic.Session.AArch64.Command.code)
  | ["--editor"] => IO.println (Kraken.AArch64.print GWBasic.Session.AArch64.Input.code)
  | ["--records"] => IO.println (Kraken.AArch64.print GWBasic.AArch64.code)
  | _ => throw <| IO.userError "Usage: lake exe assembly [--editor | --records]"
