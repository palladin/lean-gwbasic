import GWBasic.Session.Terminal
import GWBasic.Session.Native.Session

namespace GWBasic.Session.Native

/-- Only the Mach-O section and export directives surround the quotations. -/
def source : String :=
  ".text\n.p2align 2\n.globl _main\n" ++
    Kraken.AArch64.print (program banner Terminal.keyBar) ++
    "\n.data\n.p2align 2\n" ++ Kraken.AArch64.print signalFlag ++ "\n"

end GWBasic.Session.Native
