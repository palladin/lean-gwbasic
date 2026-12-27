# GW-BASIC in Lean

The project targets **GW-BASIC 3.23 for DOS in text mode only**. Graphics
modes, drawing commands and graphics viewports are outside the project scope.

The interactive environment takes you from the `Ok` prompt through
entering, editing, listing and running a program. You can also pass a file
to run the smaller integer-only listing interpreter. Both entry points
have executable Lean semantics and a verified AArch64 implementation
evaluated by Kraken. The AArch64 code is the interpreter. Your BASIC
program stays in data memory.

Lean checks that the two backends agree on the implemented subset. The
[compatibility notes](docs/GW-BASIC.md) and PC-BASIC comparisons check
the behavior of that subset against GW-BASIC references.

## Try it

Use Lean 4.37.1 and Lake. The first build fetches
[Kraken](https://github.com/AeneasVerif/kraken/tree/0ed346cb96b11324208bfecc55392edd8e5a25c7)
at the revision pinned in [lakefile.toml](lakefile.toml).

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
| `20 PRINT 7` | Replace line 20. A new number inserts a line in order. |
| `EDIT 20`, `EDIT .` | Reopen a line or the current line. Backspace edits from the end. Enter saves the result. |
| `20` | Delete line 20. |
| `LIST`, `LIST 20`, `LIST -20`, `LIST 10-30`, `LIST 20-` | Show all or part of the program. A period stands for the current line. |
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

- F1 types `LIST ` and F2 types `RUN` followed by Enter. Other key captions
  are decorative. Esc erases the current input. Ctrl-C interrupts a running
  program or listing. At the prompt, Ctrl-D or Ctrl-C closes the session.
- The editor accepts up to 255 printable ASCII bytes. It supports typing
  and erasing at the end of one logical line. A full buffer rings the bell.
  Edits are kept in memory until `NEW` or exit. Disk commands and
  full-screen cursor movement remain unimplemented.
- Statements can share a line using `:`. The session supports integer
  assignments to A through Z with optional `LET`, signs and parentheses,
  hexadecimal and octal integers, literal decimals in `PRINT`, quoted
  text, `REM`, apostrophe comments and skipping `DATA`. General arithmetic,
  typed variables and DOS floating-point rounding remain open.
- `PRINT` starts a value on the next row if it would cross the right
  margin. Its layout assumes 80 columns. `LIST` normalises simple numeric
  spellings, so `?&H000a;3.40` becomes `PRINT &HA;3.4`.

Replay the [sample session](examples/session.txt) on both sides, or inspect a
bounded loop through the device trace.

```sh
lake exe gwbasic < examples/session.txt
lake exe gwbasic --kraken < examples/session.txt
printf '10 GOTO 10\nRUN\n' | lake exe gwbasic --kraken --steps 24 --trace
```

Omit the file argument to send keystrokes to the prompt. Passing `-`
selects the separate file reader. A live session has no default fuel limit.
Startup, each key (including EOF), processing a submitted line, each stored
statement and each listed line consume cycles. Additional statements after
a colon and resumptions of long internal operations also consume cycles.
Each cycle emits one `step`. Writing bytes and polling for a break cost no
extra fuel. The loop above keeps emitting `step` and `checkBreak false` until
`outOfFuel`.

The [terminal handler](GWBasic/Session/Terminal.lean) uses the alternate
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

`--tokens` shows symbolic tokens with their original one-based columns.
`--dump` shows eight statement records, including the error on line 20.
Both traces contain seven steps and print `42` and `-7`. The jump enters
the first statement on line 30. The apostrophe starts a comment, so the
last `PRINT 99` is part of the comment.

Try reaching the same error after a successful print.

```sh
printf '10 ?1:LET A=\n' | lake exe gwbasic --kraken -
```

This prints `1` and then reports `Missing operand in 10`. With `--steps 1`
the run ends before reaching the error.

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

The step numbers count executed statements. Each `PRINT` also emits a
`printInt` event at no extra fuel cost. Try a loop with no output too.

```sh
lake exe gwbasic --trace --steps 4 examples/silent.bas
lake exe gwbasic --kraken --trace --steps 4 examples/silent.bas
```

This produces four steps and `outOfFuel`. The interpreter stops after 1,000
statements by default. Use `--steps N` to set the budget. Reaching the limit
ends a bounded run with exit status 0. In normal mode the limit notice goes
to stderr, leaving stdout for the printed integers. File, syntax, encoding,
machine, and missing target errors exit with status 1. Invalid command
arguments exit with status 2.

## How the interactive proof works

[Session.State](GWBasic/Session/Spec.lean) carries a persistent interpreter
workspace. It also carries either a keyboard state or a suspended command.
[Session.loop](GWBasic/Session/Protocol.lean) uses `Program.fix` and emits a
`step` before each transition. Both backends expose the same `readKey`,
`writeByte`, `clearScreen` and `checkBreak` requests.

1. The [Lean line editor](GWBasic/Session/Keyboard.lean) starts by clearing
   the screen and writing the banner and prompt. The
   [AArch64 editor](GWBasic/Session/AArch64/Input/Code.lean) reads the banner
   at `0x700` and stores keys starting at `0x600`. Its
   [invariant](GWBasic/Session/AArch64/Input/Invariant.lean) says X19 points
   one byte past the active line and those bytes agree with the Lean list.
   Enter finishes the echo and exposes the submitted bytes.
2. The [session runner](GWBasic/Session/AArch64/Runner.lean) transfers that
   line into the interpreter workspace with a zero terminator. The
   [scanner](GWBasic/Session/Engine/Scanner.lean) recognises commands and
   builds tokens on a staging page. [Program storage](GWBasic/Session/Engine/Store.lean)
   starts at byte 1024. Each record has a little-endian 16-bit line number,
   token bytes and a zero terminator. Insertion and deletion shift the
   suffix in the direction that preserves overlapping records. Capacity is
   checked before moving any bytes. `EDIT` sends the expanded line back to
   the editor, including after a stored syntax error.
3. [Interpreter.lean](GWBasic/Session/Engine/Interpreter.lean) defines the
   fixed command dispatcher using the [word and byte operations](GWBasic/Session/Engine/Flow.lean)
   of a control-flow graph. Direct commands and stored statements share it.
   The Lean backend evaluates those operations directly. The
   [AArch64 backend](GWBasic/Session/Engine/Machine.lean) translates each
   operation to a pair of instructions once. Kraken executes those
   instructions, including memory accesses, condition flags, static
   `bl` calls and returns. There is no host-side BASIC parser in this path.
4. [Safety.lean](GWBasic/Session/Engine/Safety.lean) checks branch targets
   and return addresses. [transition_correct](GWBasic/Session/Engine/Blocks.lean)
   proves that each operation and the corresponding Kraken block produce
   the same event, preserve the register and memory relation, and avoid
   machine faults. [advance](GWBasic/Session/Engine/Run.lean) polls for
   interruption at statement and listing boundaries. It can also suspend
   a long internal operation and resume at the saved PC.
5. [cycle_spec](GWBasic/Session/AArch64/Correctness.lean) composes the editor,
   byte transfers and interpreter. Every possible key and break reply has
   matching continuations. [loop_correspond](GWBasic/Session/Simulation.lean)
   lifts this result through `Program.fix`. For depth `n`, independent fuel
   budgets of at least `n` suffice for complete and equal prefixes.
   `boot_correct` proves agreement from startup. `runKraken_eq` gives equality
   of the entire event tree at equal fuel, including exhaustion.

```lean
import GWBasic
open GWBasic GWBasic.Session

example : Agree (session boot).run
    (Session.AArch64.runKraken Session.AArch64.initial).run :=
  Session.AArch64.boot_correct
```

The theorem relates the two executions of the fixed interpreter. Fidelity
to DOS GW-BASIC is tested separately with reference transcripts. The OS
terminal adapter and the physical display are outside the proof.
[Session tests](Tests/Session.lean) include failed memory access, correction
after a syntax error, interruption and silent loops.

## Supported file source

The [tokenizer](GWBasic/Language/Tokenizer.lean) reads numbered text lines
of up to 255 bytes. It accepts CRLF, LF and CR, ignores blank lines and
treats Ctrl-Z as end of file. Use line numbers 0 through 65529. Repeating
a number replaces the entire previous line. A bare number deletes an
existing line. Execution starts at the lowest remaining number.

Keywords and names are case-insensitive. A colon separates statements
outside strings and comments, including after a quoted `DATA` field.
GW-BASIC reads `10PRINT 5` as a print statement and `PRINT42` as a name.
Spaces can occur inside numbers, so `PRINT 42 17` prints `4217`.

The [parser](GWBasic/Language/Parser.lean) translates the following subset
into executable statements.

| Statement | Behavior |
|---|---|
| `LET A = -42` or `A=-42` | Store a signed integer in A. |
| `LET B = A` | Copy the current value of A into B. |
| `PRINT -42` or `?B` | Print one integer on its own line. |
| `GOTO 30` or `GO TO 30` | Enter the first statement of line 30. A missing target reports the line containing the jump. |
| `REM text` or `' text` | Ignore the rest of the line, including colons. |
| `DATA 1,"x:y"` | Skip the fields during execution. `READ` is still unsupported. |
| `END` | Halt immediately. |

Each run starts with A through Z set to zero. An assignment, print, comment
or `DATA` advances one statement. A line containing only separators remains
a valid jump target and counts as one skip. Empty parts of other lines cost
no fuel. An empty listing or falling off the end halts normally.

Expressions support one literal or variable, parentheses and signs on
literals. Hexadecimal (`&HFFFF`) and octal (`&O177777` or `&177777`) use
signed 16-bit interpretation. All three examples give `-1`. The current
decimal and variable model still uses Lean `Int` with a signed 64-bit
limit for Kraken. GW-BASIC's default single precision, rounding and
console padding are pending.

The reader stores recognised syntax errors (2) and missing operands (22)
until execution reaches them. Unsupported features such as arithmetic,
typed or multi-character variables, strings and output lists produce a
reader diagnostic even on unreachable lines. Use `--tokens` to inspect
their spelling. The token display represents source syntax and does not
implement the DOS binary `SAVE` format.

## Representing a file program

[Syntax.lean](GWBasic/Language/Syntax.lean) defines the same program as Lean data.

```basic
10 PRINT 42
30 GOTO 10
```

```lean
import GWBasic
open GWBasic

def listing : Listing := .ofList [(10, .print (.literal 42)), (30, .goto 10)]

example : listing.first? = some 10 := rfl
example : listing.next? 10 = some 30 := rfl
example : listing.lookup? 20 = none := rfl
example : listing.lookup? 30 = some (.goto 10) := rfl
```

Each listing carries a proof that its statement line numbers are
nondecreasing. `Listing.ofLines` takes one list of statements per line.
`BasicState.index` is the zero-based position in the flattened sequence.
`Listing.findLine?` returns the first matching index for a jump.
`Listing.lookup?` returns the first statement on that line, and
`Listing.next?` returns the next distinct line number.

[State.lean](GWBasic/Language/State.lean) defines `Environment` as a function
from `Variable` (`Fin 26`) to `Int`. A is index 0 and Z is index 25. For example,
the right side of `LET B = A` is evaluated in the environment before the update.

```lean
import GWBasic
open GWBasic

def copy : Listing := .ofList [
  (10, .assign 0 (.literal 42)),
  (20, .assign 1 (.variable 0)),
  (30, .print (.variable 1))
]
```

## Inspect the file interpreter’s AArch64 data layout

```sh
lake exe gwbasic --dump examples/loop.bas
```

```text
48 bytes (2 × 24), little-endian
Address     Line                Opcode              Operand             BASIC
0x1000      0x000000000000000a  0x0000000000000001  0x000000000000002a  10 PRINT 42
0x1018      0x0000000000000014  0x0000000000000002  0x000000000000000a  20 GOTO 10
```

`--dump` encodes the listing and reads the fields back from the resulting
bytes without executing the program. It uses the same base address of
`0x1000` as the Kraken loader. The image contains only the records, so an
empty program occupies zero bytes.

Each statement has one record of three little-endian 64-bit words.
Statements on the same line repeat the line number.

| Byte offset | Field | Interpretation |
|---|---|---|
| 0 | Line | Unsigned BASIC line number |
| 8 | Opcode | For `LET`, the low three bits give the operation and the rest give the aligned destination address. Other opcodes use the whole word. |
| 16 | Operand | Signed literal, source variable address, unsigned jump target, error code or zero |

The [opcode encoding](GWBasic/AArch64/Opcode.lean) preserves the original
records for `PRINT` literals, `GOTO`, and `END`. Variables occupy 26 aligned
eight-byte slots in Kraken's data memory from `0x800` (A) to `0x8c8` (Z).
The listing starts at `0x1000`.

| Statement | Opcode word | Operand |
|---|---|---|
| `PRINT 42` | 1 | 42 |
| `GOTO 20` | 2 | 20 |
| `END` | 3 | 0 |
| `PRINT A` | 4 | `0x800` |
| `LET A = 42` | `0x805` | 42 |
| `LET B = A` | `0x80e` | `0x800` |
| Comment, `DATA` or separator-only line | 7 | 0 |
| Deferred statement error | 8 | 2 or 22 |

Run `lake exe gwbasic --dump examples/let.bas` to inspect these fields.
For `LET B = A`, the machine extracts tag 6 and destination `0x808`
from `0x80e`, loads A with `ldr`, and writes the value to B with `str`.

Encoding rejects values outside those ranges. The ordinary Lean interpreter
keeps its unbounded integers. A missing `GOTO` target remains in the image so
the interpreter can report it if the jump executes.

[Layout.lean](GWBasic/AArch64/Layout.lean) uses Kraken's little-endian word
operations for both encoding and decoding.
[Representation.lean](GWBasic/AArch64/Representation.lean) keeps the raw
opcode word in the image. The decoder rejects unknown tags, invalid variable
addresses, unknown error codes and nonzero operands for `END` or a skip.
Lean checks the correspondence in both directions.

- `Opcode.decode?_eq_some_iff` says a word decodes to a given opcode exactly
  when it equals that opcode's full 64-bit encoding.
- `encode_ok_iff` says encoding succeeds exactly when every field fits.
- `encode_spec` proves that a successful image uses 24 bytes per statement,
  decodes to the original listing, and returns the line and statement at each
  zero-based record index `i` when read at byte offset `24 * i`.

[Representation tests](Tests/Representation.lean) check the raw bytes,
integer limits, missing targets, and rejection of malformed images.

## Kraken execution in file mode

The [loader](GWBasic/AArch64/Machine.lean) maps the encoded bytes into
Kraken's data memory and sets the machine PC to `0x400`. Every listing uses
the same [AArch64 code](GWBasic/AArch64/Code.lean). The `--kraken` flag runs
Kraken's Lean instruction semantics. It does not execute native machine code.

| Register | Role |
|---|---|
| X19 | Address of the current BASIC record |
| X20 | Base address of the record array |
| X21 | Total number of records |
| X22 | Records remaining, including the current record |
| X9, X10 | Opcode and candidate line number during a jump search |
| X11 | Assignment tag, then the aligned destination address |
| X12 | Line containing the current statement, preserved during jump searches |
| X0 | Literal, source variable address, loaded value, jump target or error code |
| X30 | Return address saved by `bl emit` |

[`PC.decode`](GWBasic/AArch64/Code.lean) classifies Kraken's numeric PC as
`.dispatch`, `.emit`, `.halt`, `.missing`, `.statementError`, `.badOpcode`, or `.internal`.
The [runner](GWBasic/AArch64/Runner.lean) handles these cases in two exhaustive
matches. Adding a constructor requires handling it in both places.

- Before an instruction, `.emit` requests `printInt` with the signed value
  in X0. Kraken then executes `ret` through X30.
- After an instruction, `.dispatch` resumes the interpreter, which consumes
  statement fuel and emits `step`. The four exit labels halt, report a
  missing line or statement error, or signal an invalid opcode. At `.emit` and `.internal`,
  the runner continues to the next instruction.

In file mode, `--steps` counts BASIC statements in both backends. A separate guard allows
up to `24 + 7 * recordCount` AArch64 instructions per statement. A variable
copy takes 24 instructions. The guard also covers a full scan for a missing
jump target.

`runKraken` returns an `ExecutionTree` for each fuel budget. Its leaves have
type `RunResult (Except MachineFault Outcome)`.

| Leaf | Meaning |
|---|---|
| `.outOfFuel` | The requested BASIC statement budget ran out. |
| `.done (.ok outcome)` | BASIC halted, jumped to an undefined line or reached a statement error. |
| `.done (.error (.cpu message))` | Kraken reported an instruction error. |
| `.done (.error (.invalidOpcode word))` | The interpreter reached the bad opcode label with this value in X9. |
| `.done (.error .instructionLimit)` | The instruction guard ran out within a single statement. |
| `.done (.error (.invalidErrorCode code))` | A corrupt record requested an unknown BASIC error code. |

### What Lean has checked

For every listing that loads successfully, the two interpreters agree on all
`step` and `printInt` requests and on the final BASIC outcome. This includes
infinite loops and jumps to missing lines. The proof starts with a Lean
`Listing` and covers Kraken's AArch64 instruction semantics. Parsing source,
writing to the terminal, and running native binaries are outside its scope.

[Invariant.lean](GWBasic/AArch64/Invariant.lean) defines `Represents` at the
dispatch label. At statement index `i`, X19 points to `0x1000 + 24 * i` and X22
holds the statement count minus `i`. Each memory record corresponds to
the line and statement at the same index in the Lean listing.
Its `environment` field uses [`RepresentsEnv`](GWBasic/AArch64/Environment.lean)
to relate each Lean integer to the signed value in its slot.

- `RepresentsEnv.initial` proves that every slot starts at zero.
- `RepresentsEnv.write` proves that a store updates exactly the destination
  variable. `Cursor.write` proves that every listing record stays intact.

- `load_spec` proves that every successful load initializes the registers and
  that reading any record index recovers the corresponding line and statement.
- `enter_spec` proves the effect of the first AArch64 instruction. An empty
  listing reaches the halt label. Otherwise the machine reaches dispatch
  in a state satisfying `Represents`.
- `runKraken_entry` connects this first instruction to the runner without
  charging a BASIC statement for entering the interpreter.

The proof then follows a single statement from one dispatch to the next.

1. [Cursor.lean](GWBasic/AArch64/Cursor.lean) relates a record to three
   64-bit loads. It proves that advancing X19 and decrementing X22 preserve
   the cursor's position in the table, including the one-past-the-end case.
2. [Instructions.lean](GWBasic/AArch64/Instructions.lean) checks individual
   instructions against the executable. [Blocks.lean](GWBasic/AArch64/Blocks.lean)
   combines them into sequences such as the call to `emit` and its return.
3. [Dispatch.lean](GWBasic/AArch64/Dispatch.lean) proves `dispatch_spec`.
   After the common `step`, both sides make the same requests, then finish
   with the same outcome or resume in states satisfying `Represents`.
   Each unsuccessful `GOTO` comparison removes one candidate in seven
   instructions, so even a full scan fits the instruction bound.
4. [Correctness.lean](GWBasic/AArch64/Correctness.lean) proves
   `interpreter_correct` from any represented dispatch state and
   `listing_correct` from a successful load, including an empty listing.

## Execution and proofs

[Execute.lean](GWBasic/Interpreter/Execute.lean) executes one statement and
returns the next state or a BASIC outcome. [Interpret.lean](GWBasic/Interpreter/Interpret.lean)
uses `Control.resume` to continue or finish. The two interpreters use
`Program.fix` with `interpret.body` and `interpretKraken.body` respectively.
The agreement proof unfolds these same definitions. [Main.lean](Main.lean)
handles the resulting effect tree for both normal output and tracing.

[Productivity.lean](GWBasic/Interpreter/Productivity.lean) proves that a budget
of `n` statements suffices to observe `n` events or reach a BASIC outcome sooner.
This holds even for `10 GOTO 10`, because each jump emits a `step`. The proof
applies to every listing, independently of how the text was parsed.

```sh
lake build
lake test
lake exe compare_session
lake exe compare_pcbasic
```

[CompareSession.lean](CompareSession.lean) compares both interactive CLIs
with [eight recorded PC-BASIC sessions](Tests/Transcripts.lean) covering 128
input lines, including exact numeric padding and CRLF. To check a live
PC-BASIC installation or exercise the full 60,300-byte program store, run
these optional checks.

```sh
lake exe compare_session --pcbasic /absolute/path/to/pcbasic
lake exe compare_session --capacity
```

The [Lean comparison script](ComparePCBasic.lean) checks both command-line
backends against 108 [recorded PC-BASIC cases](Tests/PCBasic.lean). It
compares integer output, diagnostics and exit status without requiring a
local PC-BASIC installation. `lake test` also tokenizes the 42 BASIC programs
in the [compatibility notes](docs/GW-BASIC.md).

- [Program.lean](GWBasic/Semantics/Program.lean) defines typed effect trees,
  recursion with a shared fuel budget, and the monad laws.
- [TreePrefixes.lean](GWBasic/Semantics/TreePrefixes.lean) defines finite
  observations, completeness, and agreement under independent budgets.
- [Tests.lean](Tests.lean) checks fuel sharing, reply-dependent behavior,
  agreement under different fuel budgets, and silent divergence. It also runs
  the [listing](Tests/Syntax.lean), [tokenizer](Tests/Tokenizer.lean), [parser](Tests/Parser.lean), and
  [interpreter](Tests/Interpreter.lean) tests.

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

The theorem `listing_prefixes` gives explicit thresholds. To observe `n` events,
any two statement budgets `f ≥ n` and `g ≥ n` suffice. For example, on
`10 GOTO 10`, budgets of 4 and 11 both give four `step` events at depth 4.
With equal budgets, `runKraken_eq` proves equality of the entire bounded
trees, including the point of fuel exhaustion.

```lean
import GWBasic
open GWBasic GWBasic.AArch64

example {p : Listing} {s : Kraken.AArch64.MachineState} (h : load p = .ok s) :
    Agree (Except.ok <$> interpretListing p : Execution).run (runKraken s) :=
  listing_correct h
```

`Except.ok` wraps each BASIC outcome, including an undefined line. This
leaves `Except.error` for a Kraken fault. The equality proof rules out
such faults after a successful load. [Kraken tests](Tests/Kraken.lean)
apply the theorems to concrete programs and check the runners directly.
