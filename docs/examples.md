# BASIC examples

Run these examples from the project root. The first command in each group
uses the Lean specification. Add `--kraken` to run the assembly through
Kraken. For the `./bin/gwbasic` commands, first [build the native interpreter](guide.md#native-interpreter-on-apple-silicon).

## Find the divisors of a number

[examples/factors.bas](../examples/factors.bas) reads an integer with `INPUT`,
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

[The session](../examples/factors.txt) includes the edits, `RUN`, the answer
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

## Several statements on one line

[examples/compound.bas](../examples/compound.bas) uses an implicit assignment,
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

## See where precision changes

[examples/numeric.bas](../examples/numeric.bas) assigns `16777217` to both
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
patterns. See the [compatibility notes](GW-BASIC.md#expressions-and-arithmetic)
for rounding and overflow behavior.

## Addition and subtraction

[examples/addition.bas](../examples/addition.bas) updates a variable and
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
[`Parser.more`](../GWBasic/Spec/Parser.lean). It builds `(10-3)` as the
left operand of the second subtraction. The [Kraken interpreter](../GWBasic/AArch64/Interpreter/Addition.lean)
saves `10` and the first minus sign at `sumPush`. Once it reads `3`,
`sumReduce` computes `7` before `sumPush` saves the next subtraction.
In `10-(3-2)`, the opening parenthesis keeps the outer subtraction
pending until the inner one produces `1`.

## Multiplication and precedence

[examples/multiplication.bas](../examples/multiplication.bas) stores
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

The [expression parser](../GWBasic/Spec/Parser.lean) and
[Kraken operator stack](../GWBasic/AArch64/Interpreter/Operators.lean) use this
order, tightest first. Unary signs bind before `*` and `/`, followed by
`\`, `MOD`, binary `+` and `-`, then comparisons. Operators at the
same level associate to the left. In `2+3*4` the saved `+` waits for
`3*4` to produce `12`. In `2*3*4` the first product completes before the
second multiplication.

The [stack invariant](../GWBasic/Proofs/Interactive/Expression/Context.lean)
reserves six bytes per unit of remaining token weight. Saving a left
operand and an operator consumes at least two units and needs at most
eleven bytes. A 255-byte line therefore needs at most 1,530 stack bytes,
which fit between workspace offsets 64,000 and 65,535.

## Copying a variable

[examples/let.bas](../examples/let.bas) saves the value of A in B and then changes A.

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

[Back to the README](../README.md)
