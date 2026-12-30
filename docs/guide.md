# Using GW-BASIC

Use Lean 4.37.1 and Lake. The first build fetches
[Kraken](https://github.com/AeneasVerif/kraken/tree/0ed346cb96b11324208bfecc55392edd8e5a25c7)
at the revision pinned in [lakefile.toml](../lakefile.toml).

Run the commands below from the project root. For a complete program, try
[IBM’s MORTGAGE.BAS](mortgage.md) or one of the [included examples](examples.md).

## Interactive session

Start the Lean interpreter or the Kraken AArch64 interpreter.

```sh
lake exe gwbasic
lake exe gwbasic --kraken
```

The terminal clears and shows a key bar, the available program storage and
the `Ok` prompt. Type these lines in order.

```text
? "Direct mode"
30 END
10 ? "Answer";
20 PRINT 42
LIST
RUN
```

The first command prints immediately. Each numbered line goes into memory
without an `Ok` response. `LIST` sorts the lines and expands `?` to `PRINT`.
The semicolon keeps the next value on the same row, so `RUN` prints
`Answer 42` with a final space.

| At the prompt | What happens |
|---|---|
| `PRINT "Hi"`, `? -7`, `PRINT 1,2` | Print strings and numbers. A comma advances to the next 14-column zone. |
| `A=1.5`, `A%=-2.5`, `A#=.1#` | Assign three separate numeric variables. `A` and `A!` name the same single. |
| `?CINT(A);CSNG(A#);CDBL(A)` | Convert to a signed integer, single or double before printing. |
| `20 PRINT 7` | Replace line 20. A new number inserts a line in order. |
| `EDIT 20`, `EDIT .` | Reopen a line or the current line. Backspace edits from the end. Enter saves the result. |
| `20` | Delete line 20. |
| `LIST`, `LIST 20`, `LIST -20`, `LIST 10-30`, `LIST 20-` | Show all or part of the program. A period stands for the current line. |
| `SAVE "demo"`, `SAVE "demo",A` | Write the current program as numbered text to `demo.BAS`. |
| `LOAD "demo"` | Replace the program from `demo.BAS`, clear variables and return to the prompt. |
| `RUN`, `RUN 20` | Reset variables and execute from the first line or a chosen line. |
| `GOTO 20`, `STOP`, `END` | Jump without resetting variables, break, or finish. |
| `CLS` | Clear the text area and keep the program. `CLS 0` and `CLS 2` also clear it. `CLS 1` leaves it unchanged. |
| `NEW` | Clear the program and variables. |
| `SYSTEM` | Leave the session. |

A stored syntax error is reported when execution reaches it. For example,
enter `20 BAD` and then `RUN`. The interpreter reports `Syntax error in 20`
and opens `20 BAD` for correction. Press Backspace three times, type
`PRINT 7`, press Enter, then try `RUN` again. A direct error returns to a
fresh prompt.

### Function keys and program files

The bottom row shows the four active shortcuts. F1 types `LIST ` and F2
types `RUN` followed by Enter. F3 types `LOAD"` and F4 types `SAVE"`.
For either file key, type a filename and press Enter. The closing quote
is optional at the end of the line.

Try a round trip in any of the three interactive runners.

```basic
10 PRINT "HELLO"
SAVE "demo"
NEW
LOAD "demo"
LIST
RUN
```

- A quoted path without a filename extension gets `.BAS`. Relative names
  use the process's working directory. Both save forms write the expanded
  `LIST` text with CRLF endings. Saving replaces any existing file at that
  path only after the new listing has been written successfully.
- `LOAD` accepts numbered ASCII text with CRLF, LF or CR endings and an
  optional DOS Ctrl-Z. A missing file, an invalid row or a workspace
  error leaves the current program and variables in place. A successful
  load waits for `RUN`. File commands stand alone at the prompt.
  Answers to `INPUT` and `LINE INPUT` never issue file requests.
- Esc erases the current input. Ctrl-C interrupts a running program or
  listing. At the prompt, Ctrl-D or Ctrl-C closes the session.
- The editor accepts up to 255 printable ASCII bytes. It supports typing
  and erasing at the end of one logical line. A full buffer rings the bell.
  Use `SAVE` to keep edits across `NEW`, `LOAD` or exit.

### Language and display

- Statements can share a line using `:`. Assignments accept optional `LET`
  and names up to 40 characters. Numeric scalars and strings, one- and
  two-dimensional arrays with inclusive bounds, and `DEFDBL` are supported.
  Expressions include `^`, `AND`, `OR`, comparisons, string concatenation,
  `INT`, `CHR$`, `STRING$`, `ASC`, `MID$`, `STR$`, `VAL` and `LEN`.
  Loop counters and numeric `INPUT` retain the single-letter syntax.
  Quoted text, `REM`, apostrophe comments and skipping `DATA` are supported.
- `PRINT` starts a value on the next row if it would cross the right
  margin. `WIDTH` accepts 40 or 80 columns. `PRINT USING` supports one
  repeating fixed decimal field with `#` placeholders and literal margins.
  `SPC`, `KEY ON` / `OFF`, `COLOR`, `LOCATE` and `SCREEN 0` control the
  text display. CP437 box drawing characters occupy one column each.
- `LINE INPUT` reads a line into a string. `INKEY$` polls without waiting
  for Enter. Redirected input supplies an idle poll before each key so that
  a program draining pending input can still be driven by a script.
- `DEF SEG`, `PEEK` and `POKE` use an isolated emulated address space with
  up to 512 written bytes. The BIOS equipment byte selects a color display.
- `LIST` normalises simple numeric
  spellings, so `?&H000a;3.40` becomes `PRINT &HA;3.4`.

### Scripted sessions and traces

Replay the [sample session](../examples/session.txt) on both sides, or inspect a
bounded loop through the device trace.

```sh
lake exe gwbasic < examples/session.txt
lake exe gwbasic --kraken < examples/session.txt
printf '10 GOTO 10\nRUN\n' | lake exe gwbasic --kraken --steps 24 --trace
```

Omit the file argument to send keystrokes to the prompt. Passing `-`
supplies numbered lines from stdin to the same interpreter. A live session has no default fuel limit.
Startup, each key (including EOF), processing a submitted line, each stored
statement and each listed line consume cycles. Additional statements after
a colon and resumptions of long internal operations also consume cycles.
Each cycle emits one `step`. Writing bytes and polling for a break cost no
extra fuel. The loop above keeps emitting `step` and `checkBreak false` until
`outOfFuel`.

The [terminal handler](../App/Terminal.lean) uses the alternate
screen and reserves the last row for key captions. It restores the
terminal settings on exit. Piped input accepts CR, LF and CRLF. Redirected
output represents a screen clear with a form feed (byte 12).

## Native interpreter on Apple Silicon

Build once with the macOS Command Line Tools installed. The build takes no
BASIC input. It creates a standalone interpreter at `bin/gwbasic`.

```sh
lake exe native
./bin/gwbasic
```

Type `SYSTEM` to leave the prompt. Run any numbered text listing with that
same executable. You can edit or replace the file between runs.

```sh
./bin/gwbasic examples/hello.bas
./bin/gwbasic examples/compound.bas
printf '10 PRINT "Hello"\n' | ./bin/gwbasic -
./bin/gwbasic --steps 4 examples/loop.bas
```

Native runs are unbounded by default. `--steps` sets a file statement
limit. Ctrl-C interrupts a running program at the interactive prompt.
Use `lake exe native -o PATH` for a new output path. On a case-insensitive
filesystem the source directory `GWBasic/` already occupies `./gwbasic`.

## Run a numbered listing

```sh
lake exe gwbasic examples/hello.bas
lake exe gwbasic --kraken examples/hello.bas
```

Each command prints `42` and halts. To try your own program, edit the file or send
source through standard input.

```sh
printf '10 PRINT -7\n20 GOTO 40\n30 PRINT 99\n40 END\n' | lake exe gwbasic -
```

The jump skips line 30, so the only output is `-7`.

## Supported file source

When given a filename on the command line, the [Lean reader](../GWBasic/Spec/Disk.lean) and [native reader](../GWBasic/AArch64/Native/Disk.lean)
recognize unprotected tokenized files with an initial `FF` byte. They decode
line links, little-endian numeric payloads and the [supported DOS tokens](../GWBasic/Core/DiskTokens.lean)
into numbered lines before submitting them. Protected files are unsupported.
At the interactive prompt, `LOAD` accepts numbered text only.

[Batch.read](../GWBasic/Core/Batch.lean) accepts numbered ASCII text with
up to 255 bytes per line. It handles CRLF, LF and CR, ignores blank lines
and treats Ctrl-Z as end of file. A direct command in a file is an error.
Numbers range from 0 to 65529. Repeating a line number replaces the
previous line. A bare number deletes an existing line.

The file device submits the same edits as the keyboard, then issues
`RUN`. Both devices support the [interactive language subset](#interactive-session),
including quoted text, print zones, decimal literals, assignments, `CLS`,
`GOTO`, comments and `DATA`. Syntax errors are reported when reached.
An empty program exits normally. File execution ends when the interpreter
would return to the prompt.

File output omits the startup banner and command prompt. `INPUT` still
displays its prompt and echoes the answer. A number printed alone
in whole decimal digits omits its surrounding spaces for compatibility
with the original CLI. Fractions, scientific notation, strings and lists
retain their display spaces. Fatal diagnostics
go to stderr. The [file device](../GWBasic/AArch64/Execution.lean) identifies
these cases by typed events, so `PRINT "Ok"` and `PRINT " 42 "` preserve
the exact strings.

[Batch.load](../GWBasic/Core/Batch.lean) submits the file rows to either
interpreter. [Tests/Proofs/Validation.lean](../Tests/Proofs/Validation.lean) checks agreement
of the numeric core effect trees for all 144 recorded file cases. It also checks each
of the 871 numeric commands as a separate one-line stored program. File
decoding and OS stream handling are outside the agreement theorem.

## Compare the two interpreters

```sh
lake exe gwbasic --trace --steps 4 examples/loop.bas
lake exe gwbasic --kraken --trace --steps 4 examples/loop.bas
```

Both commands produce the same trace.

```text
step #1
printInt 42
step #2
step #3
printInt 42
step #4
outOfFuel
```

The step numbers count executed statements. The file trace shows an integer
output row as `printInt` at no extra fuel cost. Try a loop with no output too.

```sh
lake exe gwbasic --trace --steps 4 examples/silent.bas
lake exe gwbasic --kraken --trace --steps 4 examples/silent.bas
```

This produces four steps and `outOfFuel`. The Lean and Kraken file commands
allow unlimited cycles at a live terminal. With redirected input the default
is 20,000 cycles. Each key read for `INPUT` and each submitted answer also
consume one cycle. Use `--steps N` to set the budget. Reaching the limit
ends a bounded run with exit status 0. In normal mode the limit notice goes
to stderr, leaving stdout for program output. File, syntax, encoding,
machine, and missing target errors exit with status 1. Invalid command
arguments exit with status 2.

[Back to the README](../README.md)
