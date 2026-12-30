# GW-BASIC in Lean

The project targets **GW-BASIC 3.23 for DOS in text mode only**. Graphics
modes, drawing commands and graphics viewports are outside the project scope.

Two interpreters read BASIC programs at runtime. Both handle the interactive
prompt and numbered files, store lines in memory and execute them with `RUN`.

- `lake exe gwbasic` runs the independent [Lean specification](GWBasic/Spec/Commands.lean).
- `lake exe gwbasic --kraken` runs the [AArch64 interpreter](GWBasic/AArch64/Interpreter/TextMode.lean)
  through Kraken's instruction semantics.
- [Native execution](#native-interpreter-on-apple-silicon) runs the quoted
  AArch64 interpreter on macOS arm64 with real device handlers.

The [interactive agreement theorem](#unrestricted-interactive-agreement)
proves that the Lean specification and the Kraken semantics of the quoted
interpreter agree from boot for every keyboard, interrupt, poll and file
reply. It covers finite and infinite sessions. The [session and file
checkers](#verify-a-listing-or-session) also let you inspect specific runs.

The [compatibility notes](docs/GW-BASIC.md) record GW-BASIC
behavior and the PC-BASIC comparisons.

## Project layout

Start with [Spec/Commands.lean](GWBasic/Spec/Commands.lean) for the Lean session
or [AArch64/Interpreter/TextMode.lean](GWBasic/AArch64/Interpreter/TextMode.lean)
for the corresponding Kraken quotation.

| Directory | Responsibility |
| --- | --- |
| [GWBasic/Core](GWBasic/Core) | Effect requests, shared fuel, observations, limits and file input. |
| [GWBasic/Spec](GWBasic/Spec) | The independent Lean interpreter, from keystrokes and tokenization through parsing, storage, execution and display. |
| [GWBasic/AArch64](GWBasic/AArch64) | Kraken quotations in `Keyboard/` and `Interpreter/`, the semantic runner and native device splices in `Native/`. |
| [GWBasic/Proofs](GWBasic/Proofs) | Monad laws, productivity, CPU simulation, [interactive agreement](GWBasic/Proofs/Text/Simulation.lean) and [validation](GWBasic/Proofs/Correctness.lean). |
| [App](App) | Terminal I/O and inspection commands for the CLI. |
| [Tests](Tests) | Tests for each directory and comparisons of both interpreters in [Integration](Tests/Integration). |

Both interpreters import `Core`. Each can build without the other or the
proofs. [The architecture test](Tests/Architecture.lean) checks these import
boundaries with Lean's module information. Import `GWBasic` for the whole
library, or use one of the four entry points to study a single layer.

```sh
lake build GWBasic.Core
lake build GWBasic.Spec
lake build GWBasic.AArch64
lake build GWBasic.Proofs
```

## Try it

Use Lean 4.37.1 and Lake. The first build fetches
[Kraken](https://github.com/AeneasVerif/kraken/tree/0ed346cb96b11324208bfecc55392edd8e5a25c7)
at the revision pinned in [lakefile.toml](lakefile.toml).

### Native interpreter on Apple Silicon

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

### Run IBM's MORTGAGE.BAS

Use a terminal with at least 40 columns and 25 rows. The
[unprotected IBM listing in Microsoft's MS-DOS archive](https://github.com/microsoft/MS-DOS/blob/main/v1.25/bin/MORTGAGE.BAS)
is a binary BASIC program. The interpreter reads the original file directly.
To get a local copy and try the three runners, use the following commands.

```sh
mkdir -p .lake/samples
curl -fL https://raw.githubusercontent.com/microsoft/MS-DOS/main/v1.25/bin/MORTGAGE.BAS -o .lake/samples/MORTGAGE.BAS
lake exe native
./bin/gwbasic .lake/samples/MORTGAGE.BAS
lake exe gwbasic .lake/samples/MORTGAGE.BAS
lake exe gwbasic --kraken .lake/samples/MORTGAGE.BAS
```

Press **Space** at the title. Choose **1** to compare payments or **2**
for an amortization schedule. The menu takes one key immediately. Use
**Enter** after each number. For option 2 try `100000`, `6`, `30` and
starting payment `1`. The monthly payment is `599.55` and interest for the
first 12 payments is `5966.60`. Press **Space** for another period, enter
`0` to return to the menu or press **Esc** at the results screen to leave.

[The mortgage regression](Tests/Mortgage.lean) checks all 60 comparison
cells and the first and last pages of the schedule. It runs the supplied
file through the CLI and compares complete output, including cursor moves.

```sh
lake exe compare_pcbasic --native ./bin/gwbasic --mortgage .lake/samples/MORTGAGE.BAS
printf ' 2100000\n6\n30\n1\n\033' | lake exe verify --input - .lake/samples/MORTGAGE.BAS
```

The example runs standalone from the first line. Its optional return to
the separate IBM `SAMPLES` launcher via `CHAIN` requires disk commands
outside this subset. The sample is downloaded separately and stays out of Git.

### Find the divisors of a number

[examples/factors.bas](examples/factors.bas) reads an integer with `INPUT`,
tests each possible divisor in a `FOR` loop and calls a subroutine to print
the matches. Type a positive integer at the prompt. For `28` the six rows are
`1`, `2`, `4`, `7`, `14` and `28`.

```basic
10 INPUT "Number";N%
20 FOR I%=1 TO N%
30 IF N% MOD I%=0 THEN GOSUB 100
40 NEXT I%
50 END
100 PRINT I%
110 RETURN
```

```sh
printf '28\n' | lake exe gwbasic examples/factors.bas
printf '28\n' | lake exe gwbasic --kraken examples/factors.bas
printf '28\n' | ./bin/gwbasic examples/factors.bas
lake exe verify --session examples/factors.txt
```

[The session](examples/factors.txt) includes the edits, `RUN`, the answer
and `SYSTEM`. A file can read answers from stdin when the source comes
from a named file. Passing `-` consumes stdin for source.

| Feature | Behavior |
|---|---|
| `/` | Floating division uses single precision unless either operand is double. |
| `\` and `MOD` | Round operands to signed 16-bit integers. Division truncates toward zero. A nonzero remainder has the dividend's sign. |
| `= <> < > <= >=` | Numeric comparisons return −1 or 0. The alternate spellings `><`, `=<` and `=>` also work. |
| `IF … THEN … ELSE …` | Each arm can select a line number or statements. An `ELSE` belongs to the nearest unmatched `IF`. The `IF … GOTO` form is also accepted. |
| `INPUT` | Read one or more numeric scalars. A semicolon after the prompt adds `? `. A comma omits it. Invalid rows prompt again. |
| `FOR … TO … STEP … NEXT` | Integer or single counters, inclusive bounds, signed steps, nested loops, and `NEXT J,I`. The limit and step are evaluated once. |
| `GOSUB` and `RETURN` | Save the statement continuation, including an unfinished direct line. `RETURN 100` pops a call and redirects execution. |

Loops and subroutines share ten frames in the 64 KiB workspace. One
more nesting level reports `Out of memory`. This limit belongs to the port.
Division by zero warns and continues with a signed maximum. Integer
conversion failures and `&H8000\-1` report `Overflow` and stop the statement.

### Interactive session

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

Replay the [sample session](examples/session.txt) on both sides, or inspect a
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

The [terminal handler](App/Terminal.lean) uses the alternate
screen and reserves the last row for key captions. It restores the
terminal settings on exit. Piped input accepts CR, LF and CRLF. Redirected
output represents a screen clear with a form feed (byte 12).

### Run a numbered listing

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

### Try several statements on a line

[examples/compound.bas](examples/compound.bas) uses an implicit assignment,
hexadecimal notation, the `?` shorthand for `PRINT` and a jump over a broken line.

```basic
10 a=&H2a:?a:GO TO 30
20 LET A=
30 B=-7:PRINT B ' A colon in a comment stays here: PRINT 99
40 END
```

```sh
lake exe gwbasic --tokens examples/compound.bas
lake exe gwbasic --dump examples/compound.bas
lake exe gwbasic --trace examples/compound.bas
lake exe gwbasic --kraken --trace examples/compound.bas
```

`--tokens` shows the stored tokens. `--dump` shows the four packed lines, including the unexecuted error on line 20.
Both traces contain seven steps and print `42` and `-7`. The jump enters
the first statement on line 30. The apostrophe starts a comment, so the
last `PRINT 99` is part of the comment.

Try reaching the same error after a successful print.

```sh
printf '10 ?1:LET A=\n' | lake exe gwbasic --kraken -
```

This prints `1` and then reports `Missing operand in 10`. With `--steps 1`
the run ends before reaching the error.

### See where precision changes

[examples/numeric.bas](examples/numeric.bas) assigns `16777217` to both
`A` and `A#`. It also assigns `-2.5` to `A%`. Run it in any of these ways.

```sh
lake exe gwbasic examples/numeric.bas
lake exe gwbasic --kraken examples/numeric.bas
./bin/gwbasic examples/numeric.bas
```

```text
 1.677722E+07  16777217 -3
 16777216  16777217
 .1000000014901161  .1
```

The first row shows how `PRINT` formats each type. On the second row
`CDBL(A)` exposes the value stored in the single, which rounded to
`16777216` during assignment. The double retained `16777217`. The last
row compares a widened single literal `.1!` with the double literal `.1#`.
Every numeric item also has a trailing space.

| Name | Representation | Conversion |
|---|---|---|
| `A%` | Signed 16-bit integer | Round ties away from zero. Overflow leaves the old value in place. |
| `A` or `A!` | 4-byte Microsoft Binary Format single | Round a double using the guard byte and ties to even. |
| `A#` | 8-byte Microsoft Binary Format double | Widen a single exactly. |

Decimal literals accept `E` and `D` exponents. A suffix of `!` or `#`
selects precision, while `%` on a literal ends the number. Hexadecimal
and octal literals such as `&HFFFF` and `&O177777` denote signed 16-bit
patterns. See the [compatibility notes](docs/GW-BASIC.md#expressions-and-arithmetic)
for rounding and overflow behavior.

### Try addition and subtraction

[examples/addition.bas](examples/addition.bas) updates a variable and
prints two rows. Run the same source through any of the three commands.

```sh
lake exe gwbasic examples/addition.bas
lake exe gwbasic --kraken examples/addition.bas
./bin/gwbasic examples/addition.bas
```

```text
 42  5  32768
 9  3.75  1
```

Binary `+` and `-` group from the left, so `10-3-2` gives `5` and
`10-(3-2)` gives `9`. Unary signs bind first. A sum of integers stays
an integer when it fits. The first row shows `32767+1` promoted to
single precision. In the second row, `16777217#-16777216!` widens the
single operand to double precision before subtracting.

To follow `10-3-2` through both implementations, start with
[`Parser.more`](GWBasic/Spec/Parser.lean). It builds `(10-3)` as the
left operand of the second subtraction. The [Kraken interpreter](GWBasic/AArch64/Interpreter/Addition.lean)
saves `10` and the first minus sign at `sumPush`. Once it reads `3`,
`sumReduce` computes `7` before `sumPush` saves the next subtraction.
In `10-(3-2)`, the opening parenthesis keeps the outer subtraction
pending until the inner one produces `1`.

### Try multiplication and precedence

[examples/multiplication.bas](examples/multiplication.bas) stores
`2+3*4` in `A%` and `(2+3)*4` in `B#`, then prints both values and
their product. The second row ends with `32767*2`, which exceeds the
signed integer range and is evaluated in single precision.

```sh
lake exe gwbasic examples/multiplication.bas
lake exe gwbasic --kraken examples/multiplication.bas
./bin/gwbasic examples/multiplication.bas
lake exe verify examples/multiplication.bas
```

```text
 14  20  280
 9  65534
```

The [expression parser](GWBasic/Spec/Parser.lean) and
[Kraken operator stack](GWBasic/AArch64/Interpreter/Operators.lean) use this
order, tightest first. Unary signs bind before `*` and `/`, followed by
`\`, `MOD`, binary `+` and `-`, then comparisons. Operators at the
same level associate to the left. In `2+3*4` the saved `+` waits for
`3*4` to produce `12`. In `2*3*4` the first product completes before the
second multiplication.

The [stack invariant](GWBasic/Proofs/Interactive/Expression/Context.lean)
reserves six bytes per unit of remaining token weight. Saving a left
operand and an operator consumes at least two units and needs at most
eleven bytes. A 255-byte line therefore needs at most 1,530 stack bytes,
which fit between workspace offsets 64,000 and 65,535.

### Try a variable copy

[examples/let.bas](examples/let.bas) saves the value of A in B and then changes A.

```basic
10 LET A = 42
20 LET B = A
30 LET A = -7
40 PRINT B
50 PRINT A
60 END
```

```sh
lake exe gwbasic examples/let.bas
lake exe gwbasic --kraken examples/let.bas
lake exe gwbasic --kraken --trace examples/let.bas
```

Both interpreters print `42` and then `-7`. In the trace each `LET` consumes
one statement and produces a single `step`. Use `--steps 3` to stop just
before the first `PRINT`.

### Compare the two interpreters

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

## How native execution works

[Native.lean](Native.lean) prints one AArch64 assembly file and passes it to
the Darwin assembler and linker. [Native.program](GWBasic/AArch64/Native/Session.lean)
joins Kraken quotations for the entire executable, from
[`_main`](GWBasic/AArch64/Native/Process.lean) through the
[keyboard](GWBasic/AArch64/Native/Keyboard.lean), [screen](GWBasic/AArch64/Native/Screen.lean),
[editor](GWBasic/AArch64/Keyboard/Code.lean) and
[command interpreter](GWBasic/AArch64/Interpreter/TextMode.lean).
Only the Mach-O section, alignment and export directives surround the
printed quotations. The result links to macOS libSystem. BASIC source
arrives as data at runtime.

The editor types into the first 256 bytes of the workspace. Enter writes
a zero terminator. At the prompt a [quoted parser](GWBasic/AArch64/Keyboard/Files.lean)
recognizes standalone file commands. The [native file handlers](GWBasic/AArch64/Native/ProgramFile.lean)
route `LIST` to a temporary file for `SAVE` and keep a workspace snapshot
until every row of a `LOAD` succeeds. The command-line file reader also
submits `RUN` after the last row. Ordinary commands and numbered rows
enter at `Lsubmit` and use the same [scanner](GWBasic/AArch64/Interpreter/Scanner.lean),
[store](GWBasic/AArch64/Interpreter/Store.lean) and
[statement dispatcher](GWBasic/AArch64/Interpreter/Control.lean).

The [literal reader](GWBasic/AArch64/Interpreter/Literal.lean) packs MBF
values into the token stream. [MBF.lean](GWBasic/AArch64/Interpreter/MBF.lean)
handles byte access, normalization, decimal scaling and rounding.
[Number.lean](GWBasic/AArch64/Interpreter/Number.lean) evaluates operands
and stores typed scalars. [Operators.lean](GWBasic/AArch64/Interpreter/Operators.lean)
manages precedence, comparisons and division. [Addition.lean](GWBasic/AArch64/Interpreter/Addition.lean)
promotes operands and handles carry, cancellation and overflow.
[Multiplication.lean](GWBasic/AArch64/Interpreter/Multiplication.lean)
uses `MUL` for single precision and `UMULH` for the high half of a 128-bit
double-precision product. [Format.lean](GWBasic/AArch64/Interpreter/Format.lean)
supplies decimal digits for both `PRINT` and `LIST`. These Kraken quotations
use integer instructions throughout.

The [PRINT loop](GWBasic/AArch64/Interpreter/Print.lean) puts a byte
in X0 and calls `bl device_put`. The label lives inside `deviceHandlers`
and contains a single splice.

```lean
  device_put:
    ❰devices.put❱
```

The semantic instance supplies `⸨dir| ret ⸩`. At that PC the
[Kraken runner](GWBasic/AArch64/Execution.lean) issues a `writeByte`
request and Kraken executes the return. The [console runner](GWBasic/AArch64/Console.lean)
handles `device_inkey` in exactly the same way, then writes the `pollKey`
reply into X0. Values 0–255 carry a byte, 256 means idle and 257 means
closed. The native splice branches directly to `host_inkey`.

Kraken emits one observable step per interpreter cycle. A text-mode
cycle allows up to 128 × 1,024 × 1,024 instructions. The allowance
includes repeated symbol searches and fractional powers on a full line.
The numeric core uses 5 × 1,024 × 1,024 instructions per cycle. Both
budgets are separate from the fuel used to observe the sessions.

The native instance supplies `⸨dir| b host_put ⸩`.
The [native handler](GWBasic/AArch64/Native/Devices.lean) appends the byte
to a buffer and returns through X30. A flush saves volatile registers and
calls Darwin's `write`. Statement polls check the interrupt flag or the
remaining step budget in assembly.

X25 points to the 64 KiB workspace. The byte address calculation uses
`uxth` to wrap offsets at 16 bits. X26 points to 8 KiB for devices and
interpreter state, 64 KiB for temporary byte strings and 4 KiB for emulated
memory entries. Darwin reserves X18, and X29 holds the frame pointer. The native
device code, assembler, linker and OS are outside the Lean proofs.

Inspect the semantic command engine, editor, native assembly or final machine
instructions with these commands.

```sh
lake exe assembly
lake exe assembly --editor
lake exe native --asm
otool -tvV ./bin/gwbasic
```

## The independent Lean interpreter

[Spec.Session.State](GWBasic/Spec/Session.lean) distinguishes the command
editor, the editor for an `INPUT` reply and a running BASIC program.
The [tokenizer](GWBasic/Spec/Tokenizer.lean) recognizes reserved words and
inserts the implicit colon before `ELSE`. The [parser](GWBasic/Spec/Parser.lean)
recognizes the numeric core. [Typed expressions](GWBasic/Spec/Expression.lean)
read both strings and numbers in the same precedence parser. [Commands](GWBasic/Spec/Commands.lean)
combines this with the [variable environment](GWBasic/Spec/Variables.lean)
and [text display](GWBasic/Spec/Text.lean).
[Control](GWBasic/Spec/Control.lean), [loops](GWBasic/Spec/Loops.lean) and
[input](GWBasic/Spec/Input.lean) store resumable cursors in the session state.
The corresponding quotations are [Branches](GWBasic/AArch64/Interpreter/Branches.lean),
[Loops](GWBasic/AArch64/Interpreter/Loops.lean) and
[Input](GWBasic/AArch64/Interpreter/Input.lean).

```lean
import GWBasic.Spec.Parser
open GWBasic.Spec

#eval tokenize "?a"
#eval parseStatement (tokenize "?a:END")

example : tokenize "?a" = [.keyword .print, .char 'A'] := by rfl

example : parseStatement (tokenize "?a:END") =
    .ok (.print [.number (.variable ⟨'A', .single⟩)], [.keyword .finish]) := by rfl
```

Here `?a:END` contains two statements. The parser returns `PRINT A` and
leaves the tokens for `END` untouched. The variable `A` still has its name.
The interpreter looks up its value when it executes the statement.

| Component | What to read |
|---|---|
| Source | [Source.lean](GWBasic/Spec/Source.lean) defines `Token`, `Code` and numbered lines. `expand` supplies the spelling for `LIST` and `EDIT`. |
| Tokenization | [Tokenizer.lean](GWBasic/Spec/Tokenizer.lean) recognizes keywords, shorthand and numeric spellings. `parseInput` distinguishes direct input from a numbered edit. |
| Numbers | [Literal.lean](GWBasic/Spec/Numeric/Literal.lean) chooses precision. [MBF.lean](GWBasic/Spec/Numeric/MBF.lean) defines the packed words. [Conversion.lean](GWBasic/Spec/Numeric/Conversion.lean) converts values. [Format.lean](GWBasic/Spec/Numeric/Format.lean) generates decimal text. |
| Arithmetic | [Arithmetic.lean](GWBasic/Spec/Numeric/Arithmetic.lean) selects integer or MBF [addition and subtraction](GWBasic/Spec/Numeric/Addition.lean) and [multiplication](GWBasic/Spec/Numeric/Multiplication.lean). [Division.lean](GWBasic/Spec/Numeric/Division.lean) computes the floating quotient. |
| Storage | [Store.lean](GWBasic/Spec/Store.lean) keeps numbered lines in order. Each line holds its tokens, including any syntax errors. |
| Syntax | [Syntax.lean](GWBasic/Spec/Syntax.lean) defines `Statement`, `Expr`, `PrintItem` and line references. |
| Parsing | [Parser.lean](GWBasic/Spec/Parser.lean) reads one statement. A jump can skip a later error on the same line. |
| Execution | [Execute.lean](GWBasic/Spec/Execute.lean) calls `parseStatement`, then `executeStatement` matches on the result. Direct commands and stored programs use this same path. |
| Values and output | [Values.lean](GWBasic/Spec/Values.lean) evaluates expressions and updates scalar variables. [Print.lean](GWBasic/Spec/Print.lean) emits each item in order, preserving earlier output if a later item fails. |
| Diagnostics | [Syntax.lean](GWBasic/Spec/Syntax.lean) defines `Diagnostic`. [Control.lean](GWBasic/Spec/Control.lean) reports the error at the correct line and opens the editor for stored syntax errors. |

For more small examples, see the [tokenizer tests](Tests/Spec/Tokenizer.lean),
[parser tests](Tests/Spec/Parser.lean) and [execution tests](Tests/Spec/Execute.lean).
[The inspection commands](App/Inspect.lean) use the same tokenizer and edits as the file driver.
`--dump` shows workspace offsets and the [packed representation](GWBasic/Proofs/Interactive/Encoding.lean)
used by the storage proof.

[Core.loop](GWBasic/Core/Execution.lean) uses `Program.fix` and issues
`step` before each transition. [The general loop proof](GWBasic/Proofs/Spec/Productivity.lean)
gives [productivity for every session state](GWBasic/Proofs/Correctness.lean)
in Lean and Kraken. Even `10 GOTO 10` exposes a step and an interrupt poll on each jump.

[Numeric.lean](GWBasic/Proofs/Spec/Numeric.lean) proves that a canonical
single survives widening and narrowing bit for bit, that integer conversion
checks the rounded result, and that assignment preserves other variables.
[The division proof](GWBasic/Proofs/Spec/Division.lean) bounds the quotient
and shows why normalization needs at most one left shift. The
[storage tests](Tests/Integration/Numeric.lean) inspect the actual bytes
of the three scalar banks and the factors listing after running Kraken.

## Unrestricted interactive agreement

The [main theorem](GWBasic/Proofs/Text/Simulation.lean) has no premises.
It compares the interactive runners behind `lake exe gwbasic` and
`lake exe gwbasic --kraken`. Both start with an empty workspace.
`END` returns to the prompt, so the proof continues through later edits
and runs. `SYSTEM` closes the session.

```lean
import GWBasic.Proofs.Text
open GWBasic GWBasic.Core

example :
    Agree
      (Spec.Session.runText {}).run
      (AArch64.Console.runKraken AArch64.Console.initial).run :=
  Proofs.Text.interpreter_correct

#print axioms GWBasic.Proofs.Text.interpreter_correct
```

[The simulation](GWBasic/Proofs/Simulation.lean) matches each request
and proves that **every possible reply** leads to related states. The
relation covers the prompt, direct and stored statements, listings and
suspended input. A machine fault cannot match a successful transition.

`Text.interpreter_correspond` gives explicit fuel bounds. At depth `n`,
any two fuel budgets of at least `n` yield complete, equal prefixes.
Equal budgets give identical effect trees, including remaining fuel at a
leaf. This also covers a session that never terminates. The
[architecture test](Tests/Architecture.lean) checks that the proof uses
only `propext`, `Classical.choice` and `Quot.sound`.

The endpoints are the two effect trees. The proof covers requests to
read and write files and the responses they receive. OS file handling,
terminal escape decoding and execution of the linked native binary are
tested separately. Agreement concerns the implemented text-mode language.
Compatibility with GW-BASIC 3.23 is a [separate question](docs/GW-BASIC.md).

[The loader proof](GWBasic/Proofs/Text/Loader.lean) verifies both entry
vectors and every device marker in the text-mode quotation. The shared
loader indexes UTF-8 label names with a [provably injective encoding](GWBasic/Proofs/AArch64/Labels.lean).
[The editor proof](GWBasic/Proofs/Text/Boot.lean) connects boot to every
possible first submission.
Each submitted line must fit in the editor and contain printable ASCII.
The comparison continues through all later commands, break replies and
keyboard polls, file contents and save results. The proof covers arbitrary
editing before Enter, including
a full buffer, backspace, EOF and sessions that never submit a line.

[The transfer proof](GWBasic/Proofs/Text/Submission.lean) covers the input
buffer, its terminating zero and preservation of the rest of the mapped
workspace. [The entry proof](GWBasic/Proofs/Text/Entry.lean) follows the
first ordinary line through 11 actual instructions. The CPU saves the stack pointer
and skips both input continuations, reaching PC 48 before the stack reset.
No external event occurs in these 11 instructions.

[The dispatch proof](GWBasic/Proofs/Text/Dispatch.lean) starts at any
represented prompt and covers every line sent to the BASIC command vector.
Blank lines and invalid line numbers return to the editor with exactly
the specified output. For direct commands and numbered lines, the
[scanner proof](GWBasic/Proofs/Text/Packing.lean) checks each token,
including the 28 additional reserved words, decimal conversion and
overflow messages. The [mode selection proof](GWBasic/Proofs/Text/Select.lean)
checks the final zero byte, skips leading spaces and reaches either
`statement` or `edit` with the exact remaining machine fuel.

[The numbered-line proof](GWBasic/Proofs/Text/Saved.lean) follows the
edit through the next keyboard request. [Record sizing](GWBasic/Proofs/Text/RecordSize.lean)
matches the specification's `textSize` to the stored bytes, including
keywords inside strings, comments and DATA fields. [Table.edit](GWBasic/Proofs/Text/Table.lean)
proves that insertion, replacement and deletion preserve the correspondence
and ordering of the two listings. Missing-line and memory errors preserve
the workspace. A successful edit [resets variables](GWBasic/Proofs/Text/Scalars.lean)
and DEF SEG while preserving POKEs, width and the function-key bar.

[Direct dispatch](GWBasic/Proofs/Text/Statement/Direct.lean) follows the
separator loop and the [branch table](GWBasic/Proofs/Text/Statement/Branches.lean)
to the handler selected by the first token. The table proof checks all
256 byte values. [End of line](GWBasic/Proofs/Text/Statement/EndLine.lean)
covers comments and skipped `ELSE` arms. The [standalone command proof](GWBasic/Proofs/Text/Statement/Exit.lean)
follows `END`, `NEW`, `STOP` and `SYSTEM` through the prompt or exit,
including the syntax error for unexpected arguments. The
[`CHAIN` proof](GWBasic/Proofs/Text/Statement/Chain.lean) accounts for
the file error in the current environment. [DATA](GWBasic/Proofs/Text/Statement/Data.lean)
visits literal fields, including quoted colons. A statement on the same
line resumes on the corresponding suffix in [direct](GWBasic/Proofs/Text/Statement/Advance.lean)
or [stored](GWBasic/Proofs/Text/Control/Advance.lean) execution.

[Line references](GWBasic/Proofs/Text/Control/Reference.lean) are read
from packed bytes and matched against the source parser. [GOTO](GWBasic/Proofs/Text/Control/GoTo.lean)
can enter a record, report an undefined line, or, in stored execution,
[reuse the current record](GWBasic/Proofs/Text/Control/Restart.lean).
Strict ordering justifies that shortcut. [RUN and RUN n](GWBasic/Proofs/Text/Control/RunAction.lean)
clear variables and frame depth before entering the program.
[The break proof](GWBasic/Proofs/Text/Control/Stored.lean) covers both
replies to the request before a stored statement. With no active frames,
[RETURN and NEXT](GWBasic/Proofs/Text/Control/Underflow.lean) check the
stack byte and report the missing GOSUB or FOR before reading arguments.

[KEY](GWBasic/Proofs/Text/Screen/Key.lean) checks whole names and changes
the visibility flag before testing for trailing characters. The proof
covers a syntax error after the flag has changed. [CLS](GWBasic/Proofs/Text/Screen/Clear.lean)
without an argument reads the flag and either calls the clear-screen
device or emits the terminal escape sequence. Both paths return to the
same [statement boundary](GWBasic/Proofs/Text/Control/Completion.lean).

[DEFDBL](GWBasic/Proofs/Text/Defaults/Command.lean) checks each letter and
updates the inclusive range of type bytes. A bad second endpoint leaves
the entire range untouched. An error after a comma keeps earlier ranges.
For example, `DEFDBL A-LEN` leaves A unchanged and `DEFDBL A,LEN` makes A
double. Both report a syntax error because `LEN` is a reserved name.

[CLS with an argument](GWBasic/Proofs/Text/Screen/Call.lean) and
[RUN with a filename](GWBasic/Proofs/Text/Expression/File.lean) reduce to
the [same expression call](GWBasic/Proofs/Text/Expression/Call.lean).
Given the returned value and cursor, Lean checks the `CLS` conversion,
range checks, optional comma, and the order of the screen effect and
any error. For `RUN` it checks the type tag and the length byte in
the string temporary. The environment reports `Bad file number` for
an empty filename and `File not found` for a nonempty one.

[DEF SEG](GWBasic/Proofs/Text/Segment/Command.lean) checks the `SEG`
marker, the optional expression and the 16-bit conversion. The assembly
stores zero for the default segment and one plus the unsigned value for
an explicit segment. The proof checks this write before the final
syntax check, so a trailing error preserves the selected segment.

[DIM](GWBasic/Proofs/Text/Dimension/Command.lean) checks successive
array declarations, including duplicates and exhaustion of the shared
workspace. [POKE](GWBasic/Proofs/Text/Poke/Command.lean) checks both
updates to an existing byte and insertion of a new address.
[Assignments](GWBasic/Proofs/Text/Assignment/Command.lean) with or
without `LET` resolve the destination before evaluating the right-hand
side. New bindings created by that evaluation leave the selected cell
in place. The proof follows the numeric or string write and checks that
the other cells keep their values.

[Expression induction](GWBasic/Proofs/Text/Expression/Read.lean) uses
the parser's local depth and separately accounts for the number of
instructions executed. The [operand proof](GWBasic/Proofs/Text/Expression/First.lean)
covers packed numbers, decimal and radix digits, quoted strings, all
`INKEY$` replies, syntax errors, unary signs, groups and the conversions
`CINT`, `CSNG` and `CDBL`. Each recursive call stops at the operator
that belongs to its caller. The caller pops its own tag. For instance,
`2^+3^2` evaluates to 512 because the unary plus waits for the second
power, while `2^3^2` evaluates to 64.

[Expression.correct](GWBasic/Proofs/Text/Expression/Correct.lean)
combines the induction with [all nine built-ins](GWBasic/Proofs/Text/Expression/Names.lean)
and [variable reads](GWBasic/Proofs/Text/Expression/Symbols/Variable.lean).
The proof follows nested arguments on the AArch64 stack, checks array
bounds and proves [heap lookup and allocation](GWBasic/Proofs/Text/Expression/Symbols/Heap/Correct.lean)
against the stored names, dimensions and cells.

[Binary expressions](GWBasic/Proofs/Text/Expression/Binary/Resume.lean)
use the same induction. The proof checks operator decoding, including
two-character comparisons, and the precedence decision. It follows
the [push](GWBasic/Proofs/Text/Expression/Binary/Push.lean), evaluates
the right operand and [restores](GWBasic/Proofs/Text/Expression/Binary/Restore.lean)
the left operand. A saved string index points to a slot that survives
the nested call. Lean checks [string operations](GWBasic/Proofs/Text/Expression/Binary/Strings/Correct.lean),
[arithmetic](GWBasic/Proofs/Text/Expression/Binary/Arithmetic.lean) and
[logical operators](GWBasic/Proofs/Text/Expression/Binary/Logic/Correct.lean).
For `AND` and `OR` the machine converts the left operand first. This
explains why `40000 AND "A"` reports overflow, while `1 AND "A"` reports
a type mismatch.

[Exponentiation](GWBasic/Proofs/Text/Expression/Binary/Power/Correct.lean)
selects the algorithm by the type of the exponent. The
[integer loop](GWBasic/Proofs/Text/Expression/Binary/Power/Integer/Loop.lean)
rounds each square and product and stops on the first overflow.
The [real path](GWBasic/Proofs/Text/Expression/Binary/Power/Floating.lean)
converts both operands, saves the base and signs on the physical stack,
and computes the fractional part with successive square roots. The proof
accounts for each conversion warning, every bit of the square roots and
reciprocal, and the final truncation to single precision.

The [text operator stack](GWBasic/Proofs/Text/Expression/Top.lean)
starts at offset 64,000. A pending sign or group uses one byte, and a
binary operator with its saved operand uses at most eleven bytes for
at least two source tokens. The invariant bounds the stack at 1,402
bytes on a 255-character line. The formatter and native disk loader
share the output address 65,408, above the stack, so `STR$` can format
a number while earlier operands are still live.

[Row rendering](GWBasic/Proofs/Text/Listing/Render.lean) proves that the
machine emits the source listing from each packed row. [EDIT capture](GWBasic/Proofs/Text/Listing/Accept.lean)
keeps the first 255 bytes and starts the keyboard with that exact line.
[Stored syntax correction](GWBasic/Proofs/Text/Listing/Correction.lean)
combines the diagnostic, line number, stack restoration, prompt, search,
and prefill. The proof uses the failing record's position to rule out
the missing-line branch. [EDIT](GWBasic/Proofs/Text/Listing/EditCommand.lean)
handles explicit line references and the current line in either execution mode.
[LIST](GWBasic/Proofs/Text/Listing/Command.lean) selects the same rows for
every range. [Its poll proof](GWBasic/Proofs/Text/Listing/Resume.lean)
covers continuing, updating the current line and stopping with a break at
the location of the LIST command.

[The simulation rule](GWBasic/Proofs/Text/Simulation.lean) uses these
results at each prompt and handles keyboard editing during `INPUT` and
`LINE INPUT`. [The device proof](GWBasic/Proofs/Text/Devices.lean)
covers the submission branch and the `BL` and `RET` at each marker.
Every `device_inkey` reply reaches the next instruction with the reply
in X0 and the return address in X30.

The [file command proof](GWBasic/Proofs/Text/Files/Command.lean) reduces
`LOAD` and `SAVE` to the ordinary command simulation. It covers every
file reply, including arbitrary source text. [LOAD](GWBasic/Proofs/Text/Files/Load.lean)
starts with `NEW`, applies the accepted rows and rolls back on the first
error. [SAVE](GWBasic/Proofs/Text/Files/Listing.lean) follows `LIST`
through every row and proves that the bytes sent to the device match
the specification, without the final prompt.

[The screen command proof](GWBasic/Proofs/Text/Terminal/Command.lean)
covers `SCREEN`, `COLOR`, `WIDTH` and `LOCATE`. The [argument reader](GWBasic/Proofs/Text/Terminal/Loop.lean)
preserves omitted fields and checks the order of expression effects and
errors. For example, an invalid background color can follow a successful
foreground change. Both interpreters emit the same bytes before the error.

[LINE INPUT](GWBasic/Proofs/Text/LineInput/Command.lean) checks the optional
quoted prompt and resolves a string target before accepting input. The
[answer proof](GWBasic/Proofs/Text/LineInput/Arrival.lean) covers every
legal editor line, including empty and 255-byte answers. The machine
stores the answer in the selected cell before checking the saved cursor
for a statement delimiter or a trailing syntax error.

[INPUT](GWBasic/Proofs/Text/NumericInput/Command.lean) validates the
targets and emits the same prompt for direct and stored commands.
The [reply proof](GWBasic/Proofs/Text/NumericInput/Receive.lean) covers
normalization, tokenization and warnings. The [first pass](GWBasic/Proofs/Text/NumericInput/Row.lean)
validates the whole row without writing any variable. A malformed field
restarts the original prompt. The [second pass](GWBasic/Proofs/Text/NumericInput/Commit.lean)
converts and stores each accepted value in order. If a later conversion
fails, earlier assignments remain in effect.

[FOR](GWBasic/Proofs/Text/Loop/For.lean) checks the counter, evaluates and
converts the start, limit and optional step in order, and searches for
the matching `NEXT`. The proof covers nested loops, a missing `NEXT`,
and skipping a loop whose counter already exceeds its limit in the
direction of the step.

[NEXT](GWBasic/Proofs/Text/Loop/Next.lean) searches the control stack by
[comparing source positions](GWBasic/Proofs/Text/Loop/Position.lean).
A matching frame supplies the counter, bound and stride. The proof covers
the increment, overflow, the limit test and comma-separated counter lists.

[PRINT](GWBasic/Proofs/Text/Print/Command.lean) uses one list loop for
both direct and stored commands. The proof covers [numeric values](GWBasic/Proofs/Text/Print/Number.lean),
strings, CP437 display, `SPC`, comma zones, semicolons and line endings
at either screen width.

[PRINT USING](GWBasic/Proofs/Text/Print/Using/Command.lean) checks the
mask expression, rejects invalid fields and preserves the mask across
each subsequent expression. The [formatter](GWBasic/Proofs/Text/Print/Using/Value.lean)
proves rounding, sign, padding and the `%` overflow marker for integer,
single and double values. The [list proof](GWBasic/Proofs/Text/Print/Using/Values.lean)
combines both literal margins and the number into one display item,
including wrapping and the effect of a trailing separator.

The [numeric core theorem](GWBasic/Proofs/Interactive/Interpreter.lean)
`GWBasic.Proofs.interpreter_correct` covers the earlier
`Spec.Session.run` and `AArch64.runKraken` pair.
For that core, the [statement proof](GWBasic/Proofs/Interactive/Control.lean)
covers every supported token. [GOSUB](GWBasic/Proofs/Interactive/Control/GoSub.lean)
and [RETURN](GWBasic/Proofs/Interactive/Control/ReturnSub.lean) cover direct
and stored calls, quoted delimiters, comments, stack overflow and unwinding
past loop frames.

[FOR](GWBasic/Proofs/Interactive/Loop/Header.lean) evaluates the start,
bound and optional step before assigning the counter. Its
[search](GWBasic/Proofs/Interactive/Loop/Locate.lean) follows packed records
to the matching `NEXT`. [NEXT](GWBasic/Proofs/Interactive/Loop/Seek.lean)
checks the source position, increments the counter in its declared type,
then resumes the saved statement or exits the loop. The proof covers
nested loops, `NEXT J,I`, exhausted ranges, overflow and unmatched frames.

The [INPUT prompt](GWBasic/Proofs/Interactive/Input/Command.lean) and
[reply handler](GWBasic/Proofs/Interactive/Input/Receive.lean) cover custom
prompts, normalization, tokenization, scanner warnings, and restoring
the suspended statement. [Both passes](GWBasic/Proofs/Interactive/Input/Pass.lean)
are checked. The first validates the entire row without writing to memory.
The second converts and assigns each field in order.

The [architecture test](Tests/Architecture.lean) checks that the proof
depends only on `propext`, `Classical.choice` and `Quot.sound`. To replay the
proof library and its dependencies in a fresh Lean kernel environment, run

```sh
lake build GWBasic.Proofs
lake env leanchecker --fresh --verbose GWBasic.Proofs
```

The proof uses [one relation](GWBasic/Proofs/Interactive/Commands.lean) at
each session boundary. At the prompt, the editor states coincide and the
machine holds the BASIC workspace. When a program is running, the machine
must be ready to [resume the same action](GWBasic/Proofs/Interactive/Control/Resume.lean).
While waiting for an `INPUT` answer, the relation also identifies the saved
statement and destination variables. The keyboard proof covers all replies.
Submission and resumption use the same
[statement dispatcher](GWBasic/Proofs/Interactive/Control.lean).

[`interpreter_correspond`](GWBasic/Proofs/Interactive/Interpreter.lean)
gives equality of effect trees at equal fuel. With independent budgets
`f ≥ n ∧ g ≥ n`, the first `n` observations agree and are complete.
[Lean examples](Tests/Proofs/Simulation.lean) check both implications.
[Branch.lean](GWBasic/Proofs/Interactive/Branch.lean) proves unconditionally
that any discrepancy would have a finite witness consisting of keys,
break replies and an observation depth.

The [expression proof](GWBasic/Proofs/Interactive/Expression/Atom.lean) connects
the parser and evaluator to the assembly routines used by
[`PRINT`](GWBasic/Proofs/Interactive/Print/Command.lean),
[`RUN`](GWBasic/Proofs/Interactive/Expression/Run.lean),
[`CLS`](GWBasic/Proofs/Interactive/Expression/Clear.lean),
[`IF`](GWBasic/Proofs/Interactive/Control/If.lean),
[`FOR`](GWBasic/Proofs/Interactive/Loop/Header.lean) and
[assignment with or without `LET`](GWBasic/Proofs/Interactive/Assignment/Command.lean).

| Kernel-checked result | Scope |
| --- | --- |
| [`loop_stable`](GWBasic/Proofs/Stability.lean) | For depth `n`, every fuel budget of at least `n` gives the same prefix of a given loop. |
| [`Conditional.correct`](GWBasic/Proofs/Interactive/Control/If.lean) | The conditional statement selects the correct arm, including nested `IF` and line targets, given syntax correction. |
| [`Prompt.submit`](GWBasic/Proofs/Interactive/Storage.lean) | Every valid editor line reaches Kraken memory with a final zero byte, preserving the stored program and variables. |
| [`Entry.submission_correct`](GWBasic/Proofs/Interactive/Language.lean) | Every submission at a represented prompt returns to editing or enters tokenization with the correct number and source suffix. |
| [`keyword_lookup`](GWBasic/Proofs/Interactive/Keywords.lean) | For every candidate word, the two keyword tables agree on the token byte and the scanner mode. |
| [`Scan.tokenize`](GWBasic/Proofs/Interactive/Tokenizer.lean) | The scanner stages the source tokens, with matching numeric payloads, line references and overflow warnings. |
| [`Store.edit_matches`](GWBasic/Proofs/Interactive/Store.lean) | All numbered edits preserve the workspace representation and line ordering. Deleting a missing line and exceeding program capacity report the same errors and leave the workspace intact. |
| [`Arithmetic.reduce`](GWBasic/Proofs/Interactive/Addition/Reduce.lean) | Each addition, subtraction or multiplication produces the specified typed value and any overflow warning. |
| [`Expression.operators`](GWBasic/Proofs/Interactive/Expression/Reduce.lean) | Operator stack pushes, reductions and exits, including division, `MOD`, comparisons and numeric warnings. |
| [`Expression.chain`](GWBasic/Proofs/Interactive/Expression/Chain.lean) | The operator stack implements precedence, left association, grouped subexpressions and diagnostics. |
| [`Format.format`](GWBasic/Proofs/Interactive/Format/Render.lean) | For every packed single or double, the assembly writes the same magnitude text as the spec and reports its byte count. |
| [`Listing.renderLine`](GWBasic/Proofs/Interactive/Listing/Numbers.lean) | The line writer emits the expanded source for `LIST` and captures the editable prefix for `EDIT` and automatic correction. |
| [`session_correct`](GWBasic/Proofs/Correctness.lean) | A successful script check gives `Agree` for all break replies and observation depths. |

For example, the [line-number proof](GWBasic/Proofs/Interactive/Digits.lean)
tracks the scanner in X4 and the end of the last accepted digit in X19.
In `1 0   PRINT 42` the embedded space belongs to the number 10. Only
one space after the zero is a separator, leaving two in the stored text.
For `65530`, [the diagnostic proof](GWBasic/Proofs/Interactive/Diagnostic.lean)
follows the actual device calls through `Syntax error\r\nOk\r\n` and the
return to a fresh editor.

## Verify a listing or session

Use `--text-session KEYS [DEPTH]` to check the text-mode interpreters
from boot. Only `readKey` is scripted. Each `INKEY$` branches over idle,
closed and all 256 bytes. Break polls branch over both replies. The checker
compares `SAVE` paths and contents and follows both success and failure.
It leaves unrestricted `LOAD` requests unverified since a file can contain
arbitrary text. Verification never reads or writes a prompt file. For example,
the second command checks the possibility of waiting forever as well as
getting a byte or closing the input.

```sh
printf '?INT\nKEY OFF:CLS 0\nSYSTEM\n' | lake exe verify --text-session -
printf '10 A$=INKEY$:IF A$="" THEN 10 ELSE PRINT ASC(A$)\nRUN\n' | lake exe verify --text-session -
```

[The session theorem](GWBasic/Proofs/Text/Session.lean) proves agreement at
every observation depth when the check succeeds. The search limit defaults
to 1,000 cycles per branch. A failed search is inconclusive unless a
distinguishing prefix is found. The checker also looks for such a prefix
using idle polls and no breaks. [The counterexample theorem](GWBasic/Proofs/Text/Observation.lean)
shows why a single difference at the canonical fuel disproves agreement.

For text-mode files, `--input KEYS FILE [DEPTH]` reads a
binary or ASCII listing and the keys for one terminating session. Use
`-` as the keys filename to read from stdin. The default limit is 20,000
cycles. The [script theorem](GWBasic/Proofs/Script.lean) gives `Agree`
for every observation depth under these fixed replies and no interrupts.
The checker compares the two drivers on the decoded rows, including
the actual Kraken CPU. Hitting the limit or a CPU fault fails the check.
The disk decoder, OS drivers and native binary are tested separately.

The following commands check the numeric core for all break replies.

```sh
lake exe verify examples/hello.bas
lake exe verify examples/numeric.bas
lake exe verify examples/loop.bas
lake exe verify examples/silent.bas
lake exe verify --session examples/session.txt
lake exe verify --session examples/factors.txt
printf '10 PRINT 42\n20 GOTO 10\n' | lake exe verify -
```

The [checker](GWBasic/Proofs/Validation.lean) compares requests and
continuations between successive steps. It follows **both** answers to
every `checkBreak`. A branch succeeds when both interpreters finish normally
or a complete pair of states repeats. The repeated pair supplies the
invariant for the loop. A fault or a different request fails the check.

Use `--session` for programs that need `INPUT`. A file-only check would
need to cover every possible answer. For `--session`, each line ending
supplies Enter. The [replay](GWBasic/Proofs/Replay.lean)
retains `readKey` requests and continues only along the scripted replies,
then supplies EOF. Use a final newline to submit the last command.
The optional final argument sets the maximum search depth, which defaults
to 1,000 cycles per branch. Reaching the bound with a new pair of states
leaves the result unverified. Long sessions with many interrupt points
can take time because the search explores every break path.

A successful check gives `Agree` for **every observation depth** for that
input. The depth limit only bounds the search for a proof. The two
interpreters can have independent execution fuel budgets.

```lean
import GWBasic.Proofs.Correctness
open GWBasic GWBasic.Core GWBasic.Proofs GWBasic.Proofs.Validation

example {rows : Batch.Rows} {limit : Nat}
    (pass : checkFile rows limit = true) :
    Agree (Batch.run Spec.batch rows).run (Batch.run AArch64.batch rows).run :=
  file_correct pass
```

[`Proofs.session_correct`](GWBasic/Proofs/Correctness.lean) proves the corresponding result for a fixed
key sequence. Native linkage and the OS device handlers are tested separately.

### How the numeric core checker reaches Kraken

The checker evaluates the [instruction model](GWBasic/Proofs/AArch64/Model.lean)
to compare full machine states efficiently. A separate proof connects this
model to Kraken for every input.

1. The [AArch64 editor](GWBasic/AArch64/Keyboard/Code.lean) reads the
   banner at `0x700` and stores keys starting at `0x600`.
   Its [invariant](GWBasic/Proofs/AArch64/Keyboard/Invariant.lean) says X19
   points one byte past the active line and the bytes match the
   [Lean editor](GWBasic/Spec/Keyboard.lean).
2. The [runner](GWBasic/AArch64/Runner.lean) copies the submitted
   line with a zero terminator. The [scanner](GWBasic/AArch64/Interpreter/Scanner.lean)
   builds tokens on a staging page. [Stored lines](GWBasic/AArch64/Interpreter/Store.lean)
   start at byte 1024. Each record has a little-endian 16-bit line number,
   token bytes and a zero terminator.
3. The [instruction model](GWBasic/Proofs/AArch64/Semantics.lean) uses
   sparse registers and memory. Kraken uses `Instr.interp` on its full
   machine state. [Checked.lean](GWBasic/AArch64/Checked.lean)
   validates instruction forms, fallthroughs, branches and returns.
   Lean's kernel checks that the linked quotation passes validation.
   [Layout.lean](GWBasic/Proofs/Interactive/Layout.lean) checks the addresses,
   instructions and device labels used in the input proofs.
   [Site.lean](GWBasic/Proofs/Interactive/Site.lean) resolves instruction
   addresses from the linked quotation. For example, `pc%L.sumInt_4`
   denotes the instruction four bytes after `sumInt`. Inserting code
   before a label moves the corresponding proof references with it.
   Reordering instructions inside a block still requires checking its offsets.
   [CPU.rule_supported](GWBasic/Proofs/AArch64/Checked.lean) proves that each
   accepted instruction has a simulation rule.
   [CPU.transition_correct](GWBasic/Proofs/AArch64/Transition.lean) proves matching
   effects, preservation of the state relation and freedom from CPU faults.
4. [AArch64.runKraken_eq_model](GWBasic/Proofs/AArch64/Correctness.lean)
   and [AArch64.File.runKraken_eq_model](GWBasic/Proofs/AArch64/Batch.lean)
   give equality of the model and Kraken effect trees at equal fuel.

[Tests/AArch64/BadPrint.lean](Tests/AArch64/BadPrint.lean) changes one instruction in a
test copy of the quotation. [The regression test](Tests/Integration/Batch.lean)
checks that this copy prints `53` for `PRINT 42` while the Lean spec
still prints `42`.

## Supported file source

The [Lean reader](GWBasic/Spec/Disk.lean) and [native reader](GWBasic/AArch64/Native/Disk.lean)
recognize unprotected tokenized files with an initial `FF` byte. They decode
line links, little-endian numeric payloads and the [supported DOS tokens](GWBasic/Core/DiskTokens.lean)
into numbered lines before submitting them. Protected files are unsupported.

[Batch.read](GWBasic/Core/Batch.lean) accepts numbered ASCII text with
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
go to stderr. The [file device](GWBasic/AArch64/Execution.lean) identifies
these cases by typed events, so `PRINT "Ok"` and `PRINT " 42 "` preserve
the exact strings.

[Batch.load](GWBasic/Core/Batch.lean) submits the file rows to either
interpreter. [Tests/Proofs/Validation.lean](Tests/Proofs/Validation.lean) checks agreement
of the numeric core effect trees for all 144 recorded file cases. It also checks each
of the 871 numeric commands as a separate one-line stored program. File
decoding and OS stream handling are outside the agreement theorem.

## Running the tests

```sh
lake build
lake test
lake exe compare_session
lake exe compare_pcbasic
```

[CompareSession.lean](CompareSession.lean) compares both interactive CLIs
with [43 recorded PC-BASIC sessions](Tests/Transcripts.lean) covering 490
input lines, including exact numeric padding and CRLF. To check a live
PC-BASIC installation or exercise the full 60,300-byte program store, run
these optional checks.

```sh
lake exe compare_session --pcbasic /absolute/path/to/pcbasic
lake exe compare_session --pcbasic /absolute/path/to/pcbasic --numeric
lake exe compare_session --capacity
```

The optional `--numeric` run takes [871 additional commands](Tests/NumericInputs.lean)
through exponent limits, rounding boundaries, conversions, arithmetic and diagnostics.
It obtains the expected bytes directly from PC-BASIC.

On Apple Silicon, pass the path to the same built interpreter to both
suites. The file suite also replaces a listing on disk between runs.

```sh
lake exe native
lake exe compare_session --native ./bin/gwbasic
lake exe compare_pcbasic --native ./bin/gwbasic
```

The [Lean comparison script](ComparePCBasic.lean) checks both command-line
backends against 144 [recorded PC-BASIC cases](Tests/PCBasic.lean). It
compares display output, diagnostics and exit status without requiring a
local PC-BASIC installation. `lake test` also tokenizes the 42 BASIC programs
in the [compatibility notes](docs/GW-BASIC.md).

- [Program.lean](GWBasic/Core/Program.lean) defines typed effect trees,
  recursion with a shared fuel budget and the visible run result. The
  [monad laws](GWBasic/Proofs/Core/Program.lean) use the private fuel representation.
- [Observation.lean](GWBasic/Core/Observation.lean) defines finite
  observations, completeness, and agreement under independent budgets.
- [Tests/Core/Program.lean](Tests/Core/Program.lean) checks fuel sharing, reply-dependent behavior,
  agreement under different fuel budgets, and silent divergence.

## Benchmarking native Kraken against the Lean spec

On Apple Silicon, run `lake exe bench`. The [Lean benchmark](Bench.lean)
builds a temporary native interpreter and compares it with the compiled
`gwbasic` executable in its default spec mode. To use an existing build,
run `lake exe bench --native ./bin/gwbasic`.

Each file test runs one million BASIC statements after setup. `GOTO`
jumps to itself. `PRINT` alternates `PRINT 42` and `GOTO 10`, producing
500,000 rows. Each arithmetic loop alternates one assignment with
`GOTO 20`. The addition tests start at 1 and execute `A=7-A+3`. The
multiplication tests start at 3 and execute `A=A*-1`. Each loop uses
the same type suffix on the variable and all literals. A separate
check prints the first two results, 9 and 1 or −3 and 3.

`Session` pipes 1,000 repetitions of two numbered edits, `LIST`, `RUN`
and `NEW` into one interactive session. The timer includes process launch
and pipe I/O. It excludes builds, input generation and checks of exit
status, stdout and stderr.

After one warmup, the benchmark alternates which executable runs first
and reports median wall times over seven trials. The file baseline loads
the same program and runs only its initialization. The session baseline
enters `SYSTEM` immediately. Subtracting each baseline from its full time
estimates execution time. Speedup divides the spec estimate by the native
estimate.

## Comparing two runs

For each observation depth, `Equivalent p q` requires the same prefix for every
pair of sufficiently large fuel budgets. The two budgets can differ. The
comparison includes every possible reply, and matching timeouts count as equal.

`Productive p` requires every branch of that prefix to reach the requested
depth or return successfully once the budget is large enough.

```lean
def Agree (p q : Nat → Freer E (RunResult α)) : Prop :=
  Equivalent p q ∧ Productive p
```

The theorem `Equivalent.productive_right` transfers productivity from `p` to
`q`. The theorem `agree_iff_prefixes` lets a proof establish completeness and
equality together using one pair of fuel thresholds.
