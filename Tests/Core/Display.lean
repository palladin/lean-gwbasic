import GWBasic.Core.Display

open GWBasic.Core

#guard Terminal.key? 31 == none && Terminal.key? 65 == some (.text 65 (by decide))
#guard Terminal.key? 8 == some .backspace && Terminal.key? 127 == some .backspace
#guard Terminal.key? 13 == some .enter && Terminal.key? 10 == some .enter
#guard Terminal.key? 4 == some .eof
#guard ["OP", "[11~", "[[A"].all (Terminal.shortcut · == "LIST ")
#guard ["OQ", "[12~", "[[B"].all (Terminal.shortcut · == "RUN\r")
#guard ["OR", "[13~", "[[C"].all (Terminal.shortcut · == "LOAD\"")
#guard ["OS", "[14~", "[[D"].all (Terminal.shortcut · == "SAVE\"")
#guard ["[A", "[15~", "[[E", "OT"].all (Terminal.shortcut · == "")
#guard Terminal.keyBar 7 == ""
#guard (Terminal.keyBar 24).contains "3\x1b[7mLOAD\""
#guard !(Terminal.keyBar 31).contains "SAVE"
#guard (Terminal.keyBar 32).endsWith "4\x1b[7mSAVE\"\x1b[27m "
#guard Terminal.keyBar 80 == Terminal.keyBar 32
#guard (Terminal.clearSequence 25 80).contains "\x1b[2J\x1b[H\x1b[1;24r\x1b[25;1H"
#guard (Terminal.clearSequence 25 80).endsWith "\x1b[H\x1b[?25h"
