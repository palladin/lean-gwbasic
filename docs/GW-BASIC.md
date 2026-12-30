# GW-BASIC compatibility notes

The target is **Microsoft GW-BASIC 3.23 for DOS in text mode only** with
the usual single-precision defaults. The Lean specification and Kraken
implementation share this scope. Graphics modes and drawing commands are
out of scope. This study covers the interactive environment, numbered text
programs, scalar assignment, expressions, console output and control flow.

A precision regression in the earlier integer interpreter motivated the
numeric implementation. Both current interpreters pass this example.

```basic
10 LET A=16777217
20 PRINT A
```

| Interpreter | Stored value of A | Output bytes |
|---|---|---|
| Lean and Kraken at `ff31c5a` | 16777217 | `"16777217\n"` |
| Current Lean, Kraken and native sessions | 16777216 | `" 1.677722E+07 \r\n"` |
| PC-BASIC 2.0.8 in GW-BASIC mode | 16777216 | `" 1.677722E+07 \r\n"` |

The literal has enough digits to select double precision. Storing it in
the default single-precision variable rounds it. Printing the rounded value
is a separate operation. Widening A back to double reveals the stored value.

```basic
10 LET A=16777217
20 PRINT CDBL(A)
```

PC-BASIC output `" 16777216 \r\n"`

## Evidence and how to repeat the checks

- [Microsoft's 1983 source](https://github.com/microsoft/GW-BASIC/tree/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4)
  explains the implementation. It predates 3.23.
- [Microsoft's 1989 User's Guide and Reference](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf)
  documents the language. The page links below use PDF page numbers.
- [PC-BASIC 2.0.8](https://github.com/robhagemans/pcbasic/tree/v2.0.8)
  provides the executable reference. Its [GW-BASIC profile](https://robhagemans.github.io/pcbasic/doc/2.0/#presets)
  targets 3.23. The examples below record the port's behavior. Where sources
  disagree, check the program on the DOS 3.23 executable before deciding compatibility.

Run these checks from the repository root with Lean and Lake.

```sh
lake test
lake exe compare_session
lake exe compare_pcbasic
```

`lake test` checks that the tokenizer reads the 42 BASIC listings in this
document. Some use features beyond our current interpreter. Their output
is recorded here for future implementation work.

The [Lean comparison script](../ComparePCBasic.lean) runs both project
backends on 144 programs and checks them against [recorded PC-BASIC
results](../Tests/PCBasic.lean). It checks display output, diagnostic text,
line numbers and exit status. The file adapter removes the padding around
a whole number printed alone and preserves the spaces in fractional,
scientific and multi-item rows. The runner normalises line endings. These commands work
offline once Lake has fetched the project dependencies. On Apple Silicon,
`lake exe native` builds a reusable interpreter. Pass `--native ./bin/gwbasic`
to either comparison command to include it in the checks.

The reference captures used fresh PC-BASIC 2.0.8 sessions with GW-BASIC
syntax, double-precision math mode disabled and an 80-column display.
The quoted output here preserves spaces, CRLF (`\r\n`) and the `\xff`
marker PC-BASIC emits after a line number in a diagnostic.

## Interactive text sessions

Start with `lake exe gwbasic` or `lake exe gwbasic --kraken`. Both accept
the same keys. See the [walkthrough](../README.md#interactive-session)
and the [sample session](../examples/session.txt). These are the reference
behaviors behind the current commands.

| Topic | What the session implements |
|---|---|
| [Startup](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=17) and [key captions](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=175) | Clear the screen, show available program space and display `Ok`. The banner identifies this port. The four active captions expand to `LIST `, `RUN` with Enter, `LOAD"` and `SAVE"`. |
| [CLS](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=95) | In text mode, a missing argument, 0 or 2 clears the text area. A 1 leaves the text unchanged, as in [PC-BASIC's display logic](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/display/display.py#L508-L540). |
| [PRINT](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=256) | `?` expands to `PRINT`. Quoted strings preserve case. A nonnegative number gets a leading blank and all numbers get a trailing blank. Semicolons continue the row. Commas advance to 14-column zones. A value that would cross the 80-column margin starts on a new row. |
| [Line entry](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=25) and [EDIT](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=126) | Enter a numbered line to insert or replace it. A number alone deletes a line. Successful edits omit the prompt. `EDIT n` or `EDIT .` recalls a line. |
| [LIST](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=192) | Expand tokens for display. Show all lines, a single line or an inclusive range. Either endpoint can be omitted or written as a period for the current line. |
| [NEW](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=212) and [RUN](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=286) | `NEW` discards the program and clears variables. `RUN` clears variables and starts at the lowest line or at the specified line. An empty program returns to the prompt. |
| [Syntax error](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=345) | Unreached invalid statements stay in storage. A reached syntax error reports the line and opens it for correction. The current editor puts the cursor at the end and supports Backspace and Esc. DOS supports moving the cursor within the line. |

The editor holds 255 ASCII bytes. Expanding a short token can make an
editable line longer than the original. Only the first 255 expanded bytes
fit when recalling it. The session uses a private packed record format and
a 60,300-byte program area. DOS token sizes and free-space accounting can
differ. Graphics, full-screen editing, and resuming a stopped program
with `CONT` are outside the implemented commands.

### Prompt files

F3 and F4 insert the opening quote. At the prompt, `LOAD "demo"` reads
`demo.BAS` without executing it. Both `SAVE "demo"` and `SAVE "demo",A`
write ASCII text with CRLF endings. This port defaults to text, where DOS
GW-BASIC defaults to tokenized storage. It accepts a DOS Ctrl-Z at the
end of text and omits that byte on save. A failed load preserves the
previous workspace and a failed save leaves the destination intact.
The prompt supports literal paths and single commands. The command-line
file reader also accepts unprotected tokenized programs.

[CompareSession.lean](../CompareSession.lean) checks both CLI backends
against [the same 25 transcripts](../Tests/Transcripts.lean). It preserves
echoed input, prompt placement, CRLF and numeric spaces. It skips each
implementation's startup branding and memory lines, the initial screen
clear and the PC-BASIC prompt and diagnostic marker. The recorded cases
cover 327 typed lines. An optional live run sends them to an installed
PC-BASIC executable with the GW-BASIC preset. The optional `--numeric`
run compares [871 more commands](../Tests/NumericInputs.lean) against
fresh reference output.

```sh
lake exe compare_session --pcbasic /absolute/path/to/pcbasic
lake exe compare_session --pcbasic /absolute/path/to/pcbasic --numeric
lake exe compare_session --capacity
```

The capacity check uses the project's own record sizes. It fills the
program area and checks that a failed insertion and an oversized
replacement preserve the final line. It then deletes that line and runs
a new line in the freed space. Finally, a `FOR` with an empty range must
find its `NEXT` across 60,228 bytes of intervening records and resume
at the following `PRINT`.
[Device tests](../Tests/Integration/Session.lean) separately exercise screen clears,
Backspace correction, `EDIT`, interrupted execution and fuel exhaustion.

## Reading and executing lines

Microsoft's [line format](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=25)
allows numbers 0 through 65529 in text and up to 255 characters per line.
Lines are ordered numerically. Entering a line again replaces it, and a bare
number deletes an existing line. The [tokenised file format](https://robhagemans.github.io/pcbasic/doc/2.0/#tokenised-file-format)
has a 16-bit line field, a link to the next line and variable-length contents.
The prompt and file reader feed the same scanner. Each stored line has a
two-byte line number, a variable-length token stream and a zero terminator.
`--dump` displays the [packed bytes](../GWBasic/Proofs/Interactive/Encoding.lean)
at their offsets in the interpreter's workspace.

Microsoft's [CRUNCH](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWMAIN.ASM#L930-L1017)
tokenises keywords, constants and jump targets. Strings, comments and `DATA`
need distinct scanning rules. The port's [tokeniser](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/converter/tokeniser.py#L71-L156)
also handles `?`, apostrophe comments and unary signs. Whitespace can occur
inside a decimal number. A keyword prefix can be part of a name.

```basic
30 PRINT 3
10 PRINT 1
10 PRINT 4
20 PRINT 2
20
```

PC-BASIC output `" 4 \r\n 3 \r\n"`

```basic
0 PRINT 0
65529 PRINT 1
```

PC-BASIC output `" 0 \r\n 1 \r\n"`

```basic
10PRINT 5:? 6
```

PC-BASIC output `" 5 \r\n 6 \r\n"`

```basic
10 PRINT 42 17
```

PC-BASIC output `" 4217 \r\n"`

```basic
10 PRINT42=7:PRINT PRINT42
```

PC-BASIC output `" 7 \r\n"`

```basic
10 ?"a:b" ' comment:PRINT 2
```

PC-BASIC output `"a:b\r\n"`

Tokenisation happens on input. Many syntax checks happen only when execution
reaches a statement. Compare [NEWSTT](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWMAIN.ASM#L1627-L1717)
with the [port's dispatch loop](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/interpreter.py#L90-L125).
An early pass that rejects every malformed statement changes observable output.

```basic
10 GOTO 30
20 LET A =
30 PRINT 42
```

PC-BASIC output `" 42 \r\n"`

```basic
10 PRINT 1
20 LET A =
30 PRINT 42
```

PC-BASIC output `" 1 \r\nMissing operand in 20\xff\r\n"`

## Names, types and assignment

The [variable lookup routine](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/BIPTRG.ASM#L85-L167)
reads the suffix or consults a table indexed by the initial letter.
[RUN starts with 26 single-precision defaults](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/BIMISC.ASM#L221-L229).
`DEFINT`, `DEFSNG`, `DEFDBL` and `DEFSTR` change the table as they execute.

[Names](https://robhagemans.github.io/pcbasic/doc/2.0/#variables) start with a
letter, can contain letters, digits and periods, and are case-insensitive.
The first 40 characters are significant. Reserved words and the prefixes
`FN` and `USR` require special handling. A scalar and an array can share a name.

| Example | Type | Initial value |
|---|---|---|
| `A%` | Signed 16-bit integer, −32768 through 32767 | 0 |
| `A!` | 4-byte Microsoft Binary Format (MBF) single | 0 |
| `A#` | 8-byte MBF double | 0 |
| `A$` | String of up to 255 bytes | Empty string |

Each row denotes a distinct variable. Initially `A` selects `A!`. The
[LET keyword is optional](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=182).
[LET](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWMAIN.ASM#L2275-L2308)
resolves the destination, evaluates the expression, converts the result to
the destination type and then writes it. [Integer conversion](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH2.ASM#L230-L285)
rounds to nearest with halves away from zero and checks the resulting range.

```basic
10 a=42:PRINT A!;A%;A#;LEN(A$)
```

PC-BASIC output `" 42  0  0  0 \r\n"`

```basic
10 A=9:DEFINT A:A=5:PRINT A;A!;A%
```

PC-BASIC output `" 5  9  5 \r\n"`

```basic
10 Defint A-Z:LET AB.2=2.5:? ab.2%;AB.2!
```

PC-BASIC output `" 3  0 \r\n"`

```basic
10 A=1:A(1)=2:PRINT A;A(1)
```

PC-BASIC output `" 1  2 \r\n"`

```basic
10 A%=2.5:B%=-2.5:PRINT A%;B%
```

PC-BASIC output `" 3 -3 \r\n"`

## Expressions and arithmetic

[Microsoft's literal reader](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH1.ASM#L2044-L2159)
and [PC-BASIC's number conversion](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/values/values.py#L280-L309)
start with integer candidates. In stored expressions a leading sign is an
operator. Decimal syntax, precision, exponent and suffix affect the chosen
representation. `!` forces single and `#` forces double. `E` and `D` introduce
decimal exponents, with `D` selecting double precision. A trailing `%` on
a literal is consumed without forcing conversion to integer. Hexadecimal
and octal literals can express a signed 16-bit pattern.

I inspected the following bytes in PC-BASIC's tokenised `SAVE` output for
`10 PRINT` followed by each expression. Only the expression bytes are shown.

| Expression | Hex bytes | Interpretation |
|---|---|---|
| `32767` | `1c ff 7f` | Integer |
| `32768` | `1d 00 00 00 90` | MBF single |
| `-32768` | `ea 1d 00 00 00 90` | Negate the single literal |
| `&H8000` | `0c 00 80` | Hex integer with the sign bit set |
| `16777217` | `1f 00 00 00 80 00 00 00 99` | MBF double |

[MBF](https://robhagemans.github.io/pcbasic/doc/2.0/#mbf) stores an 8-bit
exponent in both formats. The significand has 24 or 56 bits including its
implicit leading bit. Exponent zero represents zero. The [specification](../GWBasic/Spec/Numeric/MBF.lean)
and the [Kraken routines](../GWBasic/AArch64/Interpreter/MBF.lean) use
integer arithmetic and an extra byte of precision during conversion.
In the private line store, a type marker precedes a little-endian payload
of two bytes for a decimal integer, four for a single, or eight for a double.
Line references stay in text form. The token boundary matters in `?32767%0`,
where `%` ends the first literal. Scans over stored records skip the full
payload even when one of its bytes is zero, a colon or another type marker.

PC-BASIC 2.0.8 exhibits the following behaviors in the GW-BASIC preset.
The [numeric session tests](../Tests/Transcripts.lean) preserve them.

- `CDBL(CSNG(16777219#))` prints `16777220`. In contrast, the literal
  coefficient in `CDBL(16777219!)` is truncated and prints `16777218`.
- `A%=32767.5` reports overflow and leaves the previous integer untouched.
  `A=1.7014118D38` warns and stores the largest positive single. In a
  `PRINT` list the warning appears between the preceding and current items.
- `0E1` prints `1.469368E-38`. PC-BASIC restores the implicit leading bit
  before scaling the zero coefficient by a positive power. This particular
  behavior remains unconfirmed on the original DOS executable.

[APPLOP](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWEVAL.ASM#L473-L580)
selects the operation using both operand types. In the 1983 source,
[IADD](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH1.ASM#L2440-L2467)
keeps a fitting integer sum and retries an overflowing sum in single precision.
[PC-BASIC's add and sub](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/values/values.py#L747-L767)
promote integer arithmetic earlier. The same printed result can arise from
different intermediate types.

Exponentiation makes one such difference visible. Both interpreters in
this project retain a fitting integer under unary minus. For `?100^-64`
they square in single precision, stop at the first overflow and print
`1.701412E+38` with one warning. PC-BASIC 2.0.8 promotes the negated
exponent to single precision and prints `0`. With an explicitly integer
exponent, `?100^CINT(-64)` overflows in all three. The original DOS result
for the literal case remains unconfirmed.

The following additional cases fall outside the recorded regression suite.
The Lean, Kraken and native interpreters produced identical transcripts.
The DOS 3.23 results remain unconfirmed.

| Input | This project | PC-BASIC in the GW-BASIC preset |
| --- | --- | --- |
| `?VAL("&H 4 F")` | `79` | Illegal function call |
| `?VAL("&O8")` | `0` | Illegal function call |
| `?1.70141183D38^-1` | Overflow, then `1.701412E+38` | Overflow, then `5.877472E-39` |

When the right operand is the integer −32768, the 1983 `ISUB` routine
subtracts in single precision, then calls [`$FI`](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH2.ASM#L231-L286)
to force the result back to an integer. That conversion can overflow.
PC-BASIC prints `32768` for `?0-&H8000`. The [Lean arithmetic spec](../GWBasic/Spec/Numeric/Arithmetic.lean)
keeps every fitting integer result and follows PC-BASIC for out-of-range
results, including this case. The [word-level tests](../Tests/Spec/Numeric.lean)
check the result types on both sides of the boundary. The DOS 3.23
behavior for this case remains unconfirmed.

The [Kraken implementation](../GWBasic/AArch64/Interpreter/Addition.lean)
uses a signed integer fast path. Floating-point addition and subtraction
use the wider precision of the operands. The smaller significand is
shifted to align the exponents. A sticky bit records whether any set bits
were discarded. For opposite signs, cancellation can require repeated
left shifts. The spec follows [PC-BASIC's guard-byte handling](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/values/numbers.py#L982-L1025)
before rounding. A floating overflow prints `Overflow` and continues with
the largest representable value of the same sign and precision.

For multiplication, Microsoft's [IMULT](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH1.ASM#L2468-L2486)
retains a signed 16-bit product when it fits. On overflow it multiplies
the original operands in single precision. Both interpreters follow
that rule. [PC-BASIC](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/values/values.py#L769-L777)
promotes two integers to single precision before multiplying. A double
operand selects a double product in all three implementations.

The [Lean product](../GWBasic/Spec/Numeric/Multiplication.lean) models
[PC-BASIC's floating multiplication](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/values/numbers.py#L600-L620).
The two normalized fractions multiply to a value between 1/4 inclusive
and 1 exclusive. One left shift suffices to restore the leading bit.
Four guard bits remain. A guard digit of 9 becomes 8 before rounding
halfway cases to even. For example, the exact product `16385*8201`
is 134373385. PC-BASIC prints `134373376` for `CDBL(16385*8201)`
and `134373385` for `16385#*8201#`.

[Kraken](../GWBasic/AArch64/Interpreter/Multiplication.lean) uses integer
registers. Two 24-bit single significands, each with eight guard bits,
fit a 32×32 multiplication. Doubles need a 56×56 product. With the guard
bits included, `UMULH` yields the top 64 bits of a 128-bit product.
[The proof](../GWBasic/Proofs/Interactive/Multiplication/Bounds.lean)
relates that instruction to division by 2⁶⁴ in the spec.

One underflow case depends on the reference. PC-BASIC tests the working
exponent against −31 before normalizing the product. This makes
`1D-20*1D-10` print `0` and `1E-20*1E-10` print `1E-30`.
Both implementations reproduce those results. Microsoft's 1983
[exponent routine](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH1.ASM#L2913-L2980)
uses a shared bias check for both precisions. This behavior remains
unconfirmed on the DOS 3.23 executable.

```basic
10 PRINT 32768%;1.5%;&HFFFF;&O177777;&H8000
```

PC-BASIC output `" 32768  1.5 -1 -1 -32768 \r\n"`

```basic
10 PRINT 32767+1;-32767-2
```

PC-BASIC output `" 32768 -32769 \r\n"`

```basic
10 A%=32767+1
```

PC-BASIC output `"Overflow in 10\xff\r\n"`

```basic
10 A%=32767+1-1:PRINT A%
```

PC-BASIC output `" 32767 \r\n"`

```basic
10 A=16777216:PRINT A+1-A
20 A#=16777216:PRINT A#+1-A#
```

PC-BASIC output `" 0 \r\n 1 \r\n"`

```basic
10 PRINT 12345678-12345677;1D8+1-1D8;1E8+1-1E8
```

PC-BASIC output `" 1  1  0 \r\n"`

```basic
10 PRINT -&H8000; 0-&H8000
```

PC-BASIC output `" 32768  32768 \r\n"`

```basic
10 A$="A":PRINT A$+"B"
```

PC-BASIC output `"AB\r\n"`

```basic
10 PRINT "A"+1
```

PC-BASIC output `"Type mismatch in 10\xff\r\n"`

The [operator table](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWDATA.ASM#L265-L324)
and the [port's precedence table](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/parser/operators.py#L15-L41)
give this order, tightest first. Binary operators at equal precedence
associate left, including exponentiation.

```text
^
unary + and -
*  /
\
MOD
binary + and -
=  <>  ><  <  >  <=  =<  >=  =>
NOT
AND
OR
XOR
EQV
IMP
```

`/` does floating-point division. `\` rounds the operands to integers
and truncates the quotient toward zero. `MOD` gives the corresponding
remainder. Comparisons produce −1 or 0. Logical operators act on integer bits.

```basic
10 PRINT -2^2;(-2)^2;2^3^2;10-3-2
```

PC-BASIC output `"-4  4  64  5 \r\n"`

```basic
10 ? 5/2;5\2;-5\2;-5 MOD 2;5.5\2
```

PC-BASIC output `" 2.5  2 -2 -1  3 \r\n"`

```basic
10 ? (1<2);(1<>1); NOT 1; (6 AND 3)
```

PC-BASIC output `"-1  0 -2  2 \r\n"`

## Output, control flow and errors

[PRINT](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=256)
can be empty or take a list. Numeric output normally reserves a sign position
and adds a trailing space. Semicolons place items next to each other. Commas
advance to a 14-column zone. A final separator suppresses the usual newline.
Column and width matter across statements. Compare [Microsoft's implementation](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GIO86.ASM#L427-L533)
and [the port's formatter](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/devices/formatter.py#L22-L65).

```basic
10 PRINT
```

PC-BASIC output `"\r\n"`

```basic
10 PRINT 42;-7;0
```

PC-BASIC output `" 42 -7  0 \r\n"`

```basic
10 PRINT "A","B";:PRINT "C"
```

PC-BASIC output `"A             BC\r\n"`

```basic
10 PRINT "abc";:PRINT "def";
```

PC-BASIC output `"abcdef"`

[IF](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWMAIN.ASM#L2578-L2628)
tests numeric zero versus nonzero. Its selected arm can jump to a line or
execute a sequence of statements on the current line. `ELSE` binds to the
nearest unmatched `IF`. A missing target matters when the jump executes.
[GOSUB and RETURN](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/interpreter.py#L309-L345)
can resume within the caller's line. PC-BASIC resumes after the first colon
outside quoted text or a comment. For example, with `100 RETURN` stored,
`GOSUB 100 "x:y":PRINT 1` prints 1, and `GOSUB 100 REM :PRINT 2` returns
to the prompt without printing. In `GOSUB 100 DATA x'y:PRINT 3` the
apostrophe belongs to the field, so the caller prints 3.

```basic
10 IF 0 THEN PRINT 1:PRINT 2 ELSE PRINT 3:PRINT 4
```

PC-BASIC output `" 3 \r\n 4 \r\n"`

```basic
10 IF 1 THEN IF 0 THEN ? "A" ELSE ? "B" ELSE ? "C"
```

PC-BASIC output `"B\r\n"`

```basic
10 IF 0 THEN 500 ELSE PRINT 1
```

PC-BASIC output `" 1 \r\n"`

```basic
10 GOTO 98
```

PC-BASIC output `"Undefined line number in 10\xff\r\n"`

```basic
10 A=5:GOSUB 100:PRINT A:END
100 A=A+1:RETURN
```

PC-BASIC output `" 6 \r\n"`

The [manual's overflow discussion](https://bitsavers.trailing-edge.com/pdf/microsoft/gw-basic/Microsoft_GW-BASIC_Users_Guide_and_Reference_1989.pdf#page=66)
claims that floating overflow and division by zero bypass trapping.
The [1983 TRAPER routine](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/MATH1.ASM#L1251-L1320)
checks for an active handler. [PC-BASIC](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/interpreter.py#L685-L719)
also distinguishes the two cases. Without a handler, the floating addition
below emits a warning, supplies the largest positive single and continues.
With a handler, control transfers to line 100. Integer assignment overflow
can also be trapped. `ERR` gives the error number and `ERL` the source line.

```basic
10 PRINT 1E38+1E38:PRINT 7
```

PC-BASIC output `"Overflow\r\n 1.701412E+38 \r\n 7 \r\n"`

```basic
10 ON ERROR GOTO 100
20 PRINT 1E38+1E38
30 PRINT 7:END
100 PRINT ERR;ERL:RESUME NEXT
```

PC-BASIC output `" 6  20 \r\n 7 \r\n"`

```basic
10 ON ERROR GOTO 100
20 A%=7:A%=32767+1:PRINT A%:END
100 PRINT ERR;ERL:RESUME NEXT
```

PC-BASIC output `" 6  20 \r\n 7 \r\n"`

The last check is particularly useful. The failed assignment preserves 7.
[RESUME NEXT](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/GWMAIN.ASM#L2471-L2523)
continues at `PRINT A%` **on line 20**. A line number alone cannot describe
that continuation.

## Loop control and numeric input

[FOR](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/interpreter.py#L389-L417)
captures the bound and step at entry. Changing N below leaves the bound
unchanged. [NEXT](https://github.com/microsoft/GW-BASIC/blob/edf82c2ebf6bfe099c2054e0ae125c3efe5769c4/NEXT86.ASM#L112-L156)
increments an integer counter in its own type before testing the limit.
This can raise overflow even when the last loop body ran successfully.

```basic
10 N=2:FOR I=1 TO N:N=0:PRINT I;:NEXT:PRINT I
```

PC-BASIC output `" 1  2  3 \r\n"`

```basic
10 FOR I%=32767 TO 32767:PRINT I%:NEXT
```

PC-BASIC output `" 32767 \r\nOverflow in 10\xff\r\n"`

When matching nested loops, a comma in `NEXT J,I` closes another loop.
Commas inside strings and comments do not. For the malformed direct command
`FOR I=1 TO 2:FOR J=1 TO 2:NEXT J DATA x,I`, PC-BASIC 2.0.8 reports
`Syntax error`. Both interpreters in this project stop looking for a
comma at `DATA` and report `FOR without NEXT`.

[Console INPUT](https://github.com/robhagemans/pcbasic/blob/v2.0.8/pcbasic/basic/implementation.py#L746-L789)
can prompt repeatedly. `INPUT` reuses the line editor and the `readKey`
effect. Both interpreters validate the complete list of numeric fields
before starting assignment. A retry repeats the original prompt. The
captured stream includes the echo of the injected keys.

```basic
10 INPUT "N";A%:PRINT A%
```

Keys `"x\r2.5\r"`

PC-BASIC output `"N? x\r\n?Redo from start\r\nN? 2.5\r\n 3 \r\n"`

## Implications for this Lean project

1. Both interpreters now support one-letter integer, single and double
   scalars, numeric literals, explicit conversions and assignment.
   [Numeric proofs](../GWBasic/Proofs/Spec/Numeric.lean) and
   [byte-level tests](../Tests/Integration/Numeric.lean) cover storage
   and conversion. The [arithmetic proof](../GWBasic/Proofs/Interactive/Addition/Reduce.lean)
   covers binary addition, subtraction and multiplication. The [expression proof](../GWBasic/Proofs/Interactive/Expression/Chain.lean)
   covers unary signs, product precedence, left association and nested groups.
   The [operator proof](../GWBasic/Proofs/Interactive/Expression/Reduce.lean) covers
   [division and numeric comparisons](../GWBasic/Spec/Values.lean) and the
   corresponding [Kraken operations](../GWBasic/AArch64/Interpreter/Operators.lean).
   The [divider bounds](../GWBasic/Proofs/Spec/Division.lean) cover the stopping
   rule and the working word size. [Exponentiation](../GWBasic/Spec/Numeric/Functions.lean)
   distinguishes an integer exponent from a floating-point exponent. The
   latter matters for `MORTGAGE.BAS`, which stores the number of months
   in a single-precision variable even for a whole number of months.
2. The [Lean tokenizer](../GWBasic/Spec/Tokenizer.lean) and
   [AArch64 scanner](../GWBasic/AArch64/Interpreter/Scanner.lean)
   each handle both keyboard and file input. Both insert an implicit colon before `ELSE`.
   A text-mode keyword ends line-number mode. For example, entering
   `10 GOTO KEY 0011.250` and typing `LIST` gives `10 GOTO KEY 11.25`.
   A listing keeps word boundaries that the parser's character lists
   would lose. `KEY&H10` lists as `KEY &H10`, while `DEF SEG&H10`
   keeps the radix literal adjacent to `SEG`. Spaces added for display
   do not count toward the program's memory limit.
   [Execution](../GWBasic/Spec/Execute.lean) reads a statement when execution reaches it. The [file driver](../GWBasic/Core/Batch.lean)
   and the [native file reader](../GWBasic/AArch64/Native/Session.lean)
   submit numbered lines and issue `RUN`. See the [executable subset](../README.md#supported-file-source).
3. [Interactive agreement](../README.md#unrestricted-interactive-agreement)
   covers the text-mode specification and the quoted Kraken interpreter
   from boot through every subsequent session state. The [simulation](../GWBasic/Proofs/Text/Simulation.lean)
   covers all keyboard, break, poll, `LOAD` and `SAVE` replies, including
   sessions that run forever. It includes both direct and stored
   [PRINT USING](../GWBasic/Proofs/Text/Print/Using/Command.lean).
   The [script checker](../GWBasic/Proofs/Script.lean) verifies terminating
   file runs with fixed input and no breaks. [Session validation](../GWBasic/Proofs/Text/Session.lean)
   also checks individual keyboard scripts.
   [The instruction proof](../GWBasic/Proofs/AArch64/Correctness.lean)
   connects the CPU model to Kraken. [Per-input validation](../GWBasic/Proofs/Correctness.lean)
   also covers particular listings and scripts that pass the [checker](../GWBasic/Proofs/Validation.lean).
   Executable comparisons check native linkage, terminal handling and
   compatibility with PC-BASIC.
