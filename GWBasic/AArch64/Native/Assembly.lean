import GWBasic.Core.Display
import GWBasic.AArch64.Native.Session

namespace GWBasic.AArch64.Native

/-- Only the Mach-O section and export directives surround the quotations. -/
def source : String :=
  ".text\n.p2align 2\n.globl _main\n" ++
    Kraken.AArch64.print (program Core.banner Core.Terminal.keyBar Core.Terminal.shortcut) ++
    "\n.data\n.p2align 2\n" ++ Kraken.AArch64.print signalFlag ++ "\n"

end GWBasic.AArch64.Native
