module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Code

open Kraken.AArch64.Parser

namespace GWBasic.Tests

/-- Change just the digit conversion in a private copy of the interpreter. -/
public def badPrintCode : Kraken.AArch64.Program :=
  AArch64.Interpreter.code.map fun d =>
    if d == ⸨dir| add x0, x22, #48 ⸩ then ⸨dir| add x0, x22, #49 ⸩ else d

end GWBasic.Tests
