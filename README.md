# GW-BASIC in Lean

Run numbered BASIC programs with `PRINT`, `GOTO`, and `END` through either the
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
line. Separate tokens with spaces or tabs. Keywords are case-insensitive,
blank lines are ignored, and the last occurrence of a line number wins.

| Statement | Behavior |
|---|---|
| `PRINT -42` | Print one signed decimal integer on its own line, then advance to the next higher line number. |
| `GOTO 30` | Jump to line 30. A missing target is an error when the jump executes. |
| `END` | Halt immediately. |

Execution starts at the lowest line number. An empty listing or falling off
the end halts normally. Line numbers use Lean's `Nat` and literals use `Int`.
Variables, expressions, strings, and historical numeric formatting are outside
this first subset.

## Representing a BASIC program

[Syntax.lean](GWBasic/Language/Syntax.lean) defines the same program as Lean data.

```basic
10 PRINT 42
30 GOTO 10
```

```lean
import GWBasic
open GWBasic

def listing : Listing := .ofList [(10, .print 42), (30, .goto 10)]

example : listing.first? = some 10 := rfl
example : listing.next? 10 = some 30 := rfl
example : listing.lookup? 20 = none := rfl
example : listing.lookup? 30 = some (.goto 10) := rfl
```

Each listing carries a proof that its stored line numbers are strictly increasing.
`Listing.next?` skips gaps and `Listing.lookup?` requires an exact match.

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
| 8 | Opcode | 1 for `PRINT`, 2 for `GOTO`, 3 for `END` |
| 16 | Operand | Signed two's-complement integer for `PRINT`, unsigned target line for `GOTO`, zero for `END` |

Encoding rejects values outside those ranges. The ordinary Lean interpreter
keeps its unbounded integers. A missing `GOTO` target remains in the image so
the interpreter can report it if the jump executes.

[Layout.lean](GWBasic/AArch64/Layout.lean) defines the byte operations.
[Representation.lean](GWBasic/AArch64/Representation.lean) proves two guarantees.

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
| X0 | Signed print argument or unsigned jump target |
| X30 | Return address saved by `bl emit` |

The [runner](GWBasic/AArch64/Runner.lean) emits `step` at the dispatch label.
Kraken executes the loads, comparisons, branches, and linear `GOTO` search.
At `emit`, the runner exposes X0 as a `printInt` request and Kraken executes
`ret` to resume the interpreter. Halt and error labels end the run.

`--steps` counts BASIC statements in both backends. A separate guard allows
up to `10 + 7 * recordCount` AArch64 instructions per statement, including
a full scan for a missing jump target. Exceeding it reports a machine fault.

### What Lean has checked

[Invariant.lean](GWBasic/AArch64/Invariant.lean) defines `Represents` at the
dispatch label. It relates the BASIC line number to the address in X19, the
remaining count in X22, and the listing stored in Kraken memory.

- `load_spec` proves that every successful load initializes the registers and
  that reading any record index recovers the corresponding BASIC line.
- `enter_spec` proves the effect of the first AArch64 instruction. An empty
  listing reaches the halt label. Otherwise the machine reaches dispatch
  in a state satisfying `Represents`.
- `runKraken_entry` connects this first instruction to the runner without
  charging a BASIC statement for entering the interpreter.

[Kraken tests](Tests/Kraken.lean) compare complete event sequences and final
results at several statement budgets. Proving that every statement preserves
the invariant or produces the matching outcome remains future work.

## Execution and proofs

[Execute.lean](GWBasic/Interpreter/Execute.lean) executes one statement and
returns the next state or a BASIC outcome. [Interpret.lean](GWBasic/Interpreter/Interpret.lean)
uses `Program.fix` to repeat that operation. [Main.lean](Main.lean) handles
the resulting effect tree for both normal output and tracing.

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

The Lean side has `interpret_productive`. To establish `Equivalent` for the
two interpreters, the remaining proof must match every `step`, `printInt`,
and terminal outcome for all sufficiently large budgets. A Kraken fault is
represented by `Except.error`, distinct from a BASIC outcome or fuel exhaustion.
