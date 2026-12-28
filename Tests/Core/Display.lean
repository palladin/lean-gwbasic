import GWBasic.Core.Display

open GWBasic.Core

#guard Terminal.key? 31 == none && Terminal.key? 65 == some (.text 65 (by decide))
#guard Terminal.key? 8 == some .backspace && Terminal.key? 127 == some .backspace
#guard Terminal.key? 13 == some .enter && Terminal.key? 10 == some .enter
#guard Terminal.key? 4 == some .eof
#guard Terminal.shortcut "OP" == "LIST " && Terminal.shortcut "[11~" == "LIST "
#guard Terminal.shortcut "OQ" == "RUN\r" && Terminal.shortcut "[12~" == "RUN\r"
#guard Terminal.shortcut "[A" == ""
#guard Terminal.keyBar 7 == ""
#guard Terminal.keyBar 40 |>.contains "5\x1b[7mCONT←"
#guard !(Terminal.keyBar 40).contains "LPT1"
#guard (Terminal.keyBar 80).contains "0\x1b[7mSCREEN"
#guard (Terminal.clearSequence 25 80).contains "\x1b[2J\x1b[H\x1b[1;24r\x1b[25;1H"
#guard (Terminal.clearSequence 25 80).endsWith "\x1b[H\x1b[?25h"
