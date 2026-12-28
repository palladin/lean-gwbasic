module

import Kraken.AArch64.Parser
public import GWBasic.Session.AArch64.Command.Code

open Kraken.AArch64.Parser

namespace GWBasic.Session.Tests

/-- Change just the digit conversion in a private copy of the interpreter. -/
public def badPrintCode : Kraken.AArch64.Program :=
  AArch64.Command.code.map fun d =>
    if d == ⸨dir| add x0, x22, #48 ⸩ then ⸨dir| add x0, x22, #49 ⸩ else d

end GWBasic.Session.Tests
