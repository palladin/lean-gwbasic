# GW-BASIC in Lean

Run numbered BASIC programs with `LET`, `PRINT`, `GOTO`, and `END` through either the
Lean interpreter or an AArch64 interpreter evaluated by Kraken. Both read
the BASIC listing at runtime.

## Try it

Use Lean 4.37.1 and Lake. The first build fetches
[Kraken](https://github.com/AeneasVerif/kraken/tree/0ed346cb96b11324208bfecc55392edd8e5a25c7)
at the revision pinned in [lakefile.toml](lakefile.toml).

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

## Supported source

The [reader](GWBasic/Language/Parser.lean) accepts one statement per numbered
line. Separate tokens with spaces or tabs. Spaces around `=` are optional.
Keywords and variable names are case-insensitive. Blank lines are ignored,
and the last occurrence of a line number wins.

| Statement | Behavior |
|---|---|
| `LET A = -42` | Store a signed decimal integer in A. |
| `LET B = A` | Copy the current value of A into B. |
| `PRINT -42` or `PRINT B` | Print one integer on its own line. |
| `GOTO 30` | Jump to line 30. A missing target is an error when the jump executes. |
| `END` | Halt immediately. |

Execution starts at the lowest line number. An empty listing or falling off
the end halts normally. Line numbers use Lean's `Nat` and literals use `Int`.
Each run starts with A through Z set to zero. `LET` and `PRINT` fall through
to the next higher line. `GOTO` preserves the current variables. Expressions
are limited to integer literals and single-letter variable reads. Arithmetic,
strings, and historical numeric formatting are outside this subset.

## Representing a BASIC program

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

Each listing carries a proof that its stored line numbers are strictly increasing.
`Listing.next?` skips gaps and `Listing.lookup?` requires an exact match.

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

## Inspect the AArch64 data layout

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

Each record has three little-endian 64-bit words.

| Byte offset | Field | Interpretation |
|---|---|---|
| 0 | Line | Unsigned BASIC line number |
| 8 | Opcode | The low three bits give the operation. For `LET`, the remaining bits give the aligned destination address. |
| 16 | Operand | Signed literal, source variable address, unsigned jump target, or zero for `END` |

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
addresses and nonzero operands for `END`. Lean checks the correspondence
in both directions.

- `Opcode.decode?_eq_some_iff` says a word decodes to a given opcode exactly
  when it equals that opcode's full 64-bit encoding.
- `encode_ok_iff` says encoding succeeds exactly when every field fits.
- `encode_spec` proves that a successful image uses 24 bytes per line,
  decodes to the original listing, and returns the original line at each
  zero-based record index `i` when read at byte offset `24 * i`.

[Representation tests](Tests/Representation.lean) check the raw bytes,
integer limits, missing targets, and rejection of malformed images.

## Kraken execution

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
| X0 | Literal, source variable address, loaded value, or jump target |
| X30 | Return address saved by `bl emit` |

[`PC.decode`](GWBasic/AArch64/Code.lean) classifies Kraken's numeric PC as
`.dispatch`, `.emit`, `.halt`, `.missing`, `.badOpcode`, or `.internal`.
The [runner](GWBasic/AArch64/Runner.lean) handles these cases in two exhaustive
matches. Adding a constructor requires handling it in both places.

- Before an instruction, `.emit` requests `printInt` with the signed value
  in X0. Kraken then executes `ret` through X30.
- After an instruction, `.dispatch` resumes the interpreter, which consumes
  statement fuel and emits `step`. The three exit labels halt, report a
  missing line, or signal an invalid opcode. At `.emit` and `.internal`,
  the runner continues to the next instruction.

`--steps` counts BASIC statements in both backends. A separate guard allows
up to `24 + 7 * recordCount` AArch64 instructions per statement. A variable
copy takes 24 instructions. The guard also covers a full scan for a missing
jump target.

`runKraken` returns an `ExecutionTree` for each fuel budget. Its leaves have
type `RunResult (Except MachineFault Outcome)`.

| Leaf | Meaning |
|---|---|
| `.outOfFuel` | The requested BASIC statement budget ran out. |
| `.done (.ok outcome)` | BASIC halted or jumped to an undefined line. |
| `.done (.error (.cpu message))` | Kraken reported an instruction error. |
| `.done (.error (.invalidOpcode word))` | The interpreter reached the bad opcode label with this value in X9. |
| `.done (.error .instructionLimit)` | The instruction guard ran out within a single statement. |

### What Lean has checked

For every listing that loads successfully, the two interpreters agree on all
`step` and `printInt` requests and on the final BASIC outcome. This includes
infinite loops and jumps to missing lines. The proof starts with a Lean
`Listing` and covers Kraken's AArch64 instruction semantics. Parsing source,
writing to the terminal, and running native binaries are outside its scope.

[Invariant.lean](GWBasic/AArch64/Invariant.lean) defines `Represents` at the
dispatch label. It relates the BASIC line number to the address in X19, the
remaining count in X22, and the listing stored in Kraken memory.
Its `environment` field uses [`RepresentsEnv`](GWBasic/AArch64/Environment.lean)
to relate each Lean integer to the signed value in its slot.

- `RepresentsEnv.initial` proves that every slot starts at zero.
- `RepresentsEnv.write` proves that a store updates exactly the destination
  variable. `Cursor.write` proves that every listing record stays intact.

- `load_spec` proves that every successful load initializes the registers and
  that reading any record index recovers the corresponding BASIC line.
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
```

- [Program.lean](GWBasic/Semantics/Program.lean) defines typed effect trees,
  recursion with a shared fuel budget, and the monad laws.
- [TreePrefixes.lean](GWBasic/Semantics/TreePrefixes.lean) defines finite
  observations, completeness, and agreement under independent budgets.
- [Tests.lean](Tests.lean) checks fuel sharing, reply-dependent behavior,
  agreement under different fuel budgets, and silent divergence. It also runs
  the [listing](Tests/Syntax.lean), [parser](Tests/Parser.lean), and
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
