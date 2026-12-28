# GW-BASIC in Lean

The project targets **GW-BASIC 3.23 for DOS in text mode only**. Graphics
modes, drawing commands and graphics viewports are outside the project scope.

Two interpreters read BASIC text at runtime. Both handle the interactive
prompt and numbered files, store lines in memory and execute them with `RUN`.

- `lake exe gwbasic` runs the independent [Lean specification](GWBasic/Spec/Session.lean).
- `lake exe gwbasic --kraken` runs the [AArch64 interpreter](GWBasic/AArch64/Interpreter/Code.lean)
  through Kraken's instruction semantics.
- [Native execution](#native-interpreter-on-apple-silicon) runs the quoted
  AArch64 interpreter on macOS arm64 with real device handlers.

Lean proves [interactive agreement from boot](#unrestricted-interactive-agreement)
for every keyboard and break reply. You can also [verify a listing or
session](#verify-a-listing-or-session) for a specific input, including infinite
loops. The [compatibility notes](docs/GW-BASIC.md) and PC-BASIC comparisons
check behavior against GW-BASIC references.

## Project layout

Start with [Spec/Session.lean](GWBasic/Spec/Session.lean) for the Lean session
or [AArch64/Interpreter/Code.lean](GWBasic/AArch64/Interpreter/Code.lean)
for the corresponding Kraken quotation.

| Directory | Responsibility |
| --- | --- |
| [GWBasic/Core](GWBasic/Core) | Effect requests, shared fuel, observations, limits and file input. |
| [GWBasic/Spec](GWBasic/Spec) | The independent Lean interpreter, from keystrokes and tokenization through parsing, storage, execution and display. |
| [GWBasic/AArch64](GWBasic/AArch64) | Kraken quotations in `Keyboard/` and `Interpreter/`, the semantic runner and native device splices in `Native/`. |
| [GWBasic/Proofs](GWBasic/Proofs) | Monad laws, productivity, CPU simulation, [interactive agreement](GWBasic/Proofs/Interactive/Interpreter.lean) and [input validation](GWBasic/Proofs/Correctness.lean). |
| [App](App) | Terminal I/O and inspection commands for the CLI. |
| [Reference](Reference) | The earlier integer-only model used by `--dump`, `--tokens` and `assembly --records`. |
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
- Statements can share a line using `:`. Assignments accept optional `LET`
  and single-letter names from A through Z. Expressions support numeric
  literals, variables, unary signs, parentheses and conversions. Binary
  arithmetic, longer names, string variables and `DEFINT` remain open.
  Quoted text, `REM`, apostrophe comments and skipping `DATA` are supported.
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

The integer reference model's `--tokens` shows symbolic tokens with their original one-based columns.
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

This produces four steps and `outOfFuel`. The Lean and Kraken file commands stop after 1,000
statements by default. Use `--steps N` to set the budget. Reaching the limit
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
[command interpreter](GWBasic/AArch64/Interpreter/Code.lean).
Only the Mach-O section, alignment and export directives surround the
printed quotations. The result links to macOS libSystem. BASIC source
arrives as data at runtime.

The editor types into the first 256 bytes of the workspace. Enter writes
a zero terminator and branches to `Lsubmit`. The file reader fills that
same buffer with each numbered row and finally submits `RUN`. Both paths
use the same [scanner](GWBasic/AArch64/Interpreter/Scanner.lean),
[store](GWBasic/AArch64/Interpreter/Store.lean) and
[statement dispatcher](GWBasic/AArch64/Interpreter/Control.lean).

The [literal reader](GWBasic/AArch64/Interpreter/Literal.lean) packs MBF
values into the token stream. [MBF.lean](GWBasic/AArch64/Interpreter/MBF.lean)
handles byte access, normalization, decimal scaling and rounding.
[Number.lean](GWBasic/AArch64/Interpreter/Number.lean) evaluates operands
and stores typed scalars. [Format.lean](GWBasic/AArch64/Interpreter/Format.lean)
supplies decimal digits for both `PRINT` and `LIST`. These Kraken quotations
use integer instructions throughout.

The [PRINT loop](GWBasic/AArch64/Interpreter/Print.lean) puts a byte
in X0 and calls `bl device_put`. The label lives inside `mkInterpreter`
and contains a single splice.

```lean
  device_put:
    ❰devices.put❱
```

The semantic instance supplies `⸨dir| ret ⸩`. At that PC the
[Kraken runner](GWBasic/AArch64/Execution.lean) issues a `writeByte`
request and Kraken executes the return.
The native instance supplies `⸨dir| b host_put ⸩`.
The [native handler](GWBasic/AArch64/Native/Devices.lean) appends the byte
to a buffer and returns through X30. A flush saves volatile registers and
calls Darwin's `write`. Statement polls check the interrupt flag or the
remaining step budget in assembly.

X25 points to the 64 KiB workspace. The byte address calculation uses
`uxth` to wrap offsets at 16 bits. X26 points to a separate 8 KiB device
area. Darwin reserves X18, and X29 holds the frame pointer. The native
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

[Spec.Session.State](GWBasic/Spec/Session.lean) contains either the line editor
and a BASIC workspace, or a suspended BASIC command. The spec imports the
keyboard and language modules. It can run without the quotation, registers
or machine memory.

You can study the tokenizer and parser without starting a session.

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

| Stage | What to read |
|---|---|
| Source | [Source.lean](GWBasic/Spec/Source.lean) defines `Token`, `Code` and numbered lines. `expand` supplies the spelling for `LIST` and `EDIT`. |
| Tokenization | [Tokenizer.lean](GWBasic/Spec/Tokenizer.lean) recognizes keywords, shorthand and numeric spellings. `parseInput` distinguishes direct input from a numbered edit. |
| Numbers | [Literal.lean](GWBasic/Spec/Numeric/Literal.lean) chooses precision. [MBF.lean](GWBasic/Spec/Numeric/MBF.lean) defines the packed words. [Conversion.lean](GWBasic/Spec/Numeric/Conversion.lean) converts values and [Format.lean](GWBasic/Spec/Numeric/Format.lean) generates decimal text. |
| Storage | [Store.lean](GWBasic/Spec/Store.lean) keeps numbered lines in order. Each line holds its tokens, including any syntax errors. |
| Syntax | [Syntax.lean](GWBasic/Spec/Syntax.lean) defines `Statement`, `Expr`, `PrintItem` and line references. |
| Parsing | [Parser.lean](GWBasic/Spec/Parser.lean) reads one statement. A jump can skip a later error on the same line. |
| Execution | [Execute.lean](GWBasic/Spec/Execute.lean) calls `parseStatement`, then `executeStatement` matches on the result. Direct commands and stored programs use this same path. |
| Values and output | [Values.lean](GWBasic/Spec/Values.lean) evaluates expressions. [Print.lean](GWBasic/Spec/Print.lean) emits each item in order, preserving earlier output if a later item fails. |

For more small examples, see the [tokenizer tests](Tests/Spec/Tokenizer.lean),
[parser tests](Tests/Spec/Parser.lean) and [execution tests](Tests/Spec/Execute.lean).
The CLI's `--tokens` and `--dump` commands inspect the earlier
[integer reference model](#integer-reference-model).

[Core.loop](GWBasic/Core/Execution.lean) uses `Program.fix` and issues
`step` before each transition. [Productivity.lean](GWBasic/Proofs/Spec/Productivity.lean)
proves `Productive` for every Lean session state and every sequence of file
rows. Even `10 GOTO 10` exposes a step and an interrupt poll on each jump.

[Numeric.lean](GWBasic/Proofs/Spec/Numeric.lean) proves that a canonical
single survives widening and narrowing bit for bit, that integer conversion
checks the rounded result, and that assignment preserves other variables.
[The storage test](Tests/Integration/Numeric.lean) inspects the actual bytes
of the three scalar banks after running Kraken.

## Verify a listing or session

```sh
lake exe verify examples/hello.bas
lake exe verify examples/numeric.bas
lake exe verify examples/loop.bas
lake exe verify examples/silent.bas
lake exe verify --session examples/session.txt
printf '10 PRINT 42\n20 GOTO 10\n' | lake exe verify -
```

The [checker](GWBasic/Proofs/Validation.lean) compares requests and
continuations between successive steps. It follows **both** answers to
every `checkBreak`. A branch succeeds when both interpreters finish normally
or a complete pair of states repeats. The repeated pair supplies the
invariant for the loop. A fault or a different request fails the check.

For `--session`, each line ending supplies Enter. The [replay](GWBasic/Proofs/Replay.lean)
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
open GWBasic GWBasic.Core GWBasic.Proofs

example {rows : Batch.Rows} {limit : Nat}
    (pass : Validation.checkFile rows limit = true) :
    Agree (Batch.run Spec.batch rows).run (Batch.run AArch64.batch rows).run :=
  file_correct pass
```

[`Proofs.session_correct`](GWBasic/Proofs/Correctness.lean) proves the corresponding result for a fixed
key sequence. Native linkage and the OS device handlers are tested separately.

### Unrestricted interactive agreement

[`GWBasic.Proofs.interpreter_correct`](GWBasic/Proofs/Interactive/Interpreter.lean)
proves agreement from boot without a script, a search limit or any hypotheses.
You can check the statement and its dependencies in Lean.

```lean
import GWBasic.Proofs
open GWBasic GWBasic.Proofs

example :
    Agree (Spec.Session.run Spec.Session.boot).run
          (AArch64.runKraken AArch64.initial).run :=
  interpreter_correct

#print axioms GWBasic.Proofs.interpreter_correct
```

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
The proof of `cycle_matches` handles reading a key, submitting a line and
resuming after a break poll. It checks every possible reply.

[`interpreter_correspond`](GWBasic/Proofs/Interactive/Interpreter.lean)
lifts this result to the complete session. With equal fuel, the two effect
trees are equal. With independent budgets `f ≥ n ∧ g ≥ n`, the first `n`
observations agree and are complete. [Lean examples](Tests/Proofs/Simulation.lean)
check both claims. A loop such as `10 GOTO 10` keeps issuing steps even when
it prints nothing. The theorem covers the implemented text-mode language.
Compatibility with DOS GW-BASIC and the native executable are tested separately.

The [statement dispatcher](GWBasic/Proofs/Interactive/Control.lean) selects
the proof for each command.
The [expression proof](GWBasic/Proofs/Interactive/Expression/Atom.lean) connects
the parser and evaluator to the assembly routines used by
[`PRINT`](GWBasic/Proofs/Interactive/Print/Command.lean),
[`RUN`](GWBasic/Proofs/Interactive/Expression/Run.lean),
[`CLS`](GWBasic/Proofs/Interactive/Expression/Clear.lean) and
[assignment with or without `LET`](GWBasic/Proofs/Interactive/Assignment/Command.lean).

| Kernel-checked result | Scope |
| --- | --- |
| [`loop_stable`](GWBasic/Proofs/Stability.lean) | For depth `n`, every fuel budget of at least `n` gives the same prefix of a given loop. |
| [`no_counterexample`](GWBasic/Proofs/Interactive.lean) | No sequence of keys and break replies reveals a difference at any observation depth. |
| [`Prompt.submit`](GWBasic/Proofs/Interactive/Storage.lean) | Every valid editor line reaches Kraken memory with a final zero byte, preserving the stored program and variables. |
| [`Entry.submission_correct`](GWBasic/Proofs/Interactive/Language.lean) | Every submission at a represented prompt returns to editing or enters tokenization with the correct number and source suffix. |
| [`keyword_lookup`](GWBasic/Proofs/Interactive/Keywords.lean) | For every candidate word, the two keyword tables agree on the token byte and the scanner mode. |
| [`Scan.tokenize`](GWBasic/Proofs/Interactive/Tokenizer.lean) | The scanner stages the source tokens, with matching numeric payloads, line references and overflow warnings. |
| [`Store.edit_matches`](GWBasic/Proofs/Interactive/Store.lean) | All numbered edits preserve the workspace representation and line ordering. Deleting a missing line and exceeding program capacity report the same errors and leave the workspace intact. |
| [`Format.format`](GWBasic/Proofs/Interactive/Format/Render.lean) | For every packed single or double, the assembly writes the same magnitude text as the spec and reports its byte count. |
| [`Listing.renderLine`](GWBasic/Proofs/Interactive/Listing/Numbers.lean) | The line writer emits the expanded source for `LIST` and captures the editable prefix for `EDIT` and automatic correction. |
| [`replay_correct`](GWBasic/Proofs/Interactive.lean) | Every finite key script gives `Agree` for all break replies, including programs that run forever. |

For example, the [line-number proof](GWBasic/Proofs/Interactive/Digits.lean)
tracks the scanner in X4 and the end of the last accepted digit in X19.
In `1 0   PRINT 42` the embedded space belongs to the number 10. Only
one space after the zero is a separator, leaving two in the stored text.
For `65530`, [the diagnostic proof](GWBasic/Proofs/Interactive/Diagnostic.lean)
follows the actual device calls through `Syntax error\r\nOk\r\n` and the
return to a fresh editor.

### How the checker reaches Kraken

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
   [CPU.rule_supported](GWBasic/Proofs/AArch64/Checked.lean) proves that each
   accepted instruction has a simulation rule.
   [CPU.transition_correct](GWBasic/Proofs/AArch64/Transition.lean) proves matching
   effects, preservation of the state relation and freedom from CPU faults.
4. [AArch64.runKraken_eq_model](GWBasic/Proofs/AArch64/Correctness.lean)
   and [AArch64.File.runKraken_eq_model](GWBasic/Proofs/AArch64/Batch.lean)
   give equality of the model and Kraken effect trees at equal fuel.
   The checker uses these equalities to transfer its result to Kraken.

[Tests/AArch64/BadPrint.lean](Tests/AArch64/BadPrint.lean) changes one instruction in a
test copy of the quotation. [The regression test](Tests/Integration/Batch.lean)
checks that this copy prints `53` for `PRINT 42` while the Lean spec
still prints `42`.

## Supported file source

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

File output omits the banner, echo and prompt. A number printed alone
in whole decimal digits omits its surrounding spaces for compatibility
with the original CLI. Fractions, scientific notation, strings and lists
retain their display spaces. Fatal diagnostics
go to stderr. The [file device](GWBasic/AArch64/Execution.lean) identifies
these cases by typed events, so `PRINT "Ok"` and `PRINT " 42 "` preserve
the exact strings.

[Batch.load](GWBasic/Core/Batch.lean) submits the file rows to either
interpreter. [Tests/Proofs/Validation.lean](Tests/Proofs/Validation.lean) checks agreement
of their effect trees for all 124 recorded file cases. It also checks each
of the 604 numeric commands as a separate one-line stored program. File
decoding and OS stream handling are outside the agreement theorem.

## Integer reference model

The earlier integer-only model remains available for the proofs below and
the `--tokens` and `--dump` inspection commands. `lake exe assembly --records`
prints its fixed AArch64 quotation. The running interpreter uses the shared
variable-length line store described above.

The [reference tokenizer](Reference/Language/Tokenizer.lean) tracks source
columns. The [reference parser](Reference/Language/Parser.lean) builds an
ordered list of integer statements. It supports assignments, single-integer
prints, jumps, comments, skipped data and `END`.

[Syntax.lean](Reference/Language/Syntax.lean) defines the same program as Lean data.

```basic
10 PRINT 42
30 GOTO 10
```

```lean
import Reference
open GWBasic.Reference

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

[State.lean](Reference/Language/State.lean) defines `Environment` as a function
from `Variable` (`Fin 26`) to `Int`. A is index 0 and Z is index 25. For example,
the right side of `LET B = A` is evaluated in the environment before the update.

```lean
import Reference
open GWBasic.Reference

def copy : Listing := .ofList [
  (10, .assign 0 (.literal 42)),
  (20, .assign 1 (.variable 0)),
  (30, .print (.variable 1))
]
```

### Inspect the reference model’s AArch64 data layout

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

The [opcode encoding](Reference/AArch64/Opcode.lean) preserves the original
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

Encoding rejects values outside those ranges. The integer reference model
uses unbounded integers. A missing `GOTO` target remains in the image so
the interpreter can report it if the jump executes.

[Layout.lean](Reference/AArch64/Layout.lean) uses Kraken's little-endian word
operations for both encoding and decoding.
[Representation.lean](Reference/AArch64/Representation.lean) keeps the raw
opcode word in the image. The decoder rejects unknown tags, invalid variable
addresses, unknown error codes and nonzero operands for `END` or a skip.
Lean checks the correspondence in both directions.

- `Opcode.decode?_eq_some_iff` says a word decodes to a given opcode exactly
  when it equals that opcode's full 64-bit encoding.
- `encode_ok_iff` says encoding succeeds exactly when every field fits.
- `encode_spec` proves that a successful image uses 24 bytes per statement,
  decodes to the original listing, and returns the line and statement at each
  zero-based record index `i` when read at byte offset `24 * i`.

[Representation tests](Tests/Reference/Representation.lean) check the raw bytes,
integer limits, missing targets, and rejection of malformed images.

### Kraken execution of the integer reference model

The [loader](Reference/AArch64/Machine.lean) maps the encoded bytes into
Kraken's data memory and sets the machine PC to `0x400`. Every listing uses
the same [AArch64 code](Reference/AArch64/Code.lean). The reference proofs use
Kraken's Lean instruction semantics.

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

[`PC.decode`](Reference/AArch64/Code.lean) classifies Kraken's numeric PC as
`.dispatch`, `.emit`, `.halt`, `.missing`, `.statementError`, `.badOpcode`, or `.internal`.
The [runner](Reference/AArch64/Runner.lean) handles these cases in two exhaustive
matches. Adding a constructor requires handling it in both places.

- Before an instruction, `.emit` requests `printInt` with the signed value
  in X0. Kraken then executes `ret` through X30.
- After an instruction, `.dispatch` resumes the interpreter, which consumes
  statement fuel and emits `step`. The four exit labels halt, report a
  missing line or statement error, or signal an invalid opcode. At `.emit` and `.internal`,
  the runner continues to the next instruction.

Each reference statement consumes one unit of fuel. A separate guard allows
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

[Invariant.lean](Reference/AArch64/Invariant.lean) defines `Represents` at the
dispatch label. At statement index `i`, X19 points to `0x1000 + 24 * i` and X22
holds the statement count minus `i`. Each memory record corresponds to
the line and statement at the same index in the Lean listing.
Its `environment` field uses [`RepresentsEnv`](Reference/AArch64/Environment.lean)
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

1. [Cursor.lean](Reference/AArch64/Cursor.lean) relates a record to three
   64-bit loads. It proves that advancing X19 and decrementing X22 preserve
   the cursor's position in the table, including the one-past-the-end case.
2. [Instructions.lean](Reference/AArch64/Instructions.lean) checks individual
   instructions against the executable. [Blocks.lean](Reference/AArch64/Blocks.lean)
   combines them into sequences such as the call to `emit` and its return.
3. [Dispatch.lean](Reference/AArch64/Dispatch.lean) proves `dispatch_spec`.
   After the common `step`, both sides make the same requests, then finish
   with the same outcome or resume in states satisfying `Represents`.
   Each unsuccessful `GOTO` comparison removes one candidate in seven
   instructions, so even a full scan fits the instruction bound.
4. [Correctness.lean](Reference/AArch64/Correctness.lean) proves
   `interpreter_correct` from any represented dispatch state and
   `listing_correct` from a successful load, including an empty listing.

### Reference execution and proofs

[Execute.lean](Reference/Interpreter/Execute.lean) executes one statement and
returns the next state or a BASIC outcome. [Interpret.lean](Reference/Interpreter/Interpret.lean)
uses `Control.resume` to continue or finish. The two interpreters use
`Program.fix` with `interpret.body` and `interpretKraken.body` respectively.
The agreement proof unfolds these same definitions.

[Productivity.lean](Reference/Interpreter/Productivity.lean) proves that a budget
of `n` statements suffices to observe `n` events or reach a BASIC outcome sooner.
This holds even for `10 GOTO 10`, because each jump emits a `step`. The proof
applies to every listing, independently of how the text was parsed.

## Running the tests

```sh
lake build
lake test
lake exe compare_session
lake exe compare_pcbasic
```

[CompareSession.lean](CompareSession.lean) compares both interactive CLIs
with [13 recorded PC-BASIC sessions](Tests/Transcripts.lean) covering 190
input lines, including exact numeric padding and CRLF. To check a live
PC-BASIC installation or exercise the full 60,300-byte program store, run
these optional checks.

```sh
lake exe compare_session --pcbasic /absolute/path/to/pcbasic
lake exe compare_session --pcbasic /absolute/path/to/pcbasic --numeric
lake exe compare_session --capacity
```

The optional `--numeric` run takes [604 additional commands](Tests/NumericInputs.lean)
through exponent limits, rounding boundaries, conversion chains and diagnostics.
It obtains the expected bytes directly from PC-BASIC.

On Apple Silicon, pass the path to the same built interpreter to both
suites. The file suite also replaces a listing on disk between runs.

```sh
lake exe native
lake exe compare_session --native ./bin/gwbasic
lake exe compare_pcbasic --native ./bin/gwbasic
```

The [Lean comparison script](ComparePCBasic.lean) checks both command-line
backends against 124 [recorded PC-BASIC cases](Tests/PCBasic.lean). It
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
- [Tests.lean](Tests.lean) also runs the reference [listing](Tests/Reference/Syntax.lean), [tokenizer](Tests/Reference/Tokenizer.lean), [parser](Tests/Reference/Parser.lean), and
  [interpreter](Tests/Reference/Interpreter.lean) tests.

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

In the integer reference model, `listing_prefixes` gives explicit thresholds. To observe `n` events,
any two statement budgets `f ≥ n` and `g ≥ n` suffice. For example, on
`10 GOTO 10`, budgets of 4 and 11 both give four `step` events at depth 4.
With equal budgets, `runKraken_eq` proves equality of the entire bounded
trees, including the point of fuel exhaustion.

```lean
import Reference
open GWBasic GWBasic.Reference GWBasic.Reference.AArch64

example {p : Listing} {s : Kraken.AArch64.MachineState} (h : load p = .ok s) :
    Agree (Except.ok <$> interpretListing p : Execution).run (runKraken s) :=
  listing_correct h
```

`Except.ok` wraps each BASIC outcome, including an undefined line. This
leaves `Except.error` for a Kraken fault. The equality proof rules out
such faults after a successful load. [Kraken tests](Tests/Reference/Kraken.lean)
apply the theorems to concrete programs and check the runners directly.
