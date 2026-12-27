# GW-BASIC in Lean

The Lean interpreter runs numbered BASIC programs with `PRINT`, `GOTO`, and
`END`. It reads the listing at runtime. The AArch64 implementation in Kraken
and its equivalence proof are planned.

## Try it

Use Lean 4.37.1 and Lake. The project has no external package dependencies.

```sh
lake exe gwbasic examples/hello.bas
```

This prints `42` and halts. To try your own program, edit the file or send
source through standard input.

```sh
printf '10 PRINT -7\n20 GOTO 40\n30 PRINT 99\n40 END\n' | lake exe gwbasic -
```

The jump skips line 30, so the only output is `-7`.

### Watch the interpreter

```sh
lake exe gwbasic --trace --steps 4 examples/loop.bas
```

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
```

This produces four steps and `outOfFuel`. The interpreter stops after 1,000
statements by default. Use `--steps N` to set the budget. Reaching the limit
ends a bounded run with exit status 0. In normal mode the limit notice goes
to stderr, leaving stdout for the printed integers. File, syntax, and missing
target errors exit with status 1. Invalid command arguments exit with status 2.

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

The Lean side now has `interpret_productive`. The future Kraken proof must
match the exact sequence of `step` and `printInt` events and the terminal
outcome, allowing different fuel budgets.
