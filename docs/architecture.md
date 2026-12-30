# Interpreter architecture

The [Lean specification](../GWBasic/Spec/Commands.lean) and the
[AArch64 interpreter](../GWBasic/AArch64/Interpreter/TextMode.lean) each
handle the prompt, program storage and execution. A file supplies numbered
edits followed by `RUN`. Both paths use the same command loop within each
interpreter. The [agreement proof](proof.md) compares their interactive behavior.

## Project layout

| Directory | Responsibility |
| --- | --- |
| [GWBasic/Core](../GWBasic/Core) | Effect requests, shared fuel, observations, limits and file input. |
| [GWBasic/Spec](../GWBasic/Spec) | The independent Lean interpreter, from keystrokes and tokenization through parsing, storage, execution and display. |
| [GWBasic/AArch64](../GWBasic/AArch64) | Kraken quotations in `Keyboard/` and `Interpreter/`, the semantic runner and native device splices in `Native/`. |
| [GWBasic/Proofs](../GWBasic/Proofs) | Monad laws, productivity, CPU simulation, [interactive agreement](../GWBasic/Proofs/Text/Simulation.lean) and [validation](../GWBasic/Proofs/Correctness.lean). |
| [App](../App) | Terminal I/O and inspection commands for the CLI. |
| [Tests](../Tests) | Tests for each directory and comparisons of both interpreters in [Integration](../Tests/Integration). |

Both interpreters import `Core`. Each can build without the other or the
proofs. [The architecture test](../Tests/Architecture.lean) checks these import
boundaries with Lean's module information. Import `GWBasic` for the whole
library, or use one of the four entry points to study a single layer.

```sh
lake build GWBasic.Core
lake build GWBasic.Spec
lake build GWBasic.AArch64
lake build GWBasic.Proofs
```

## The independent Lean interpreter

[Spec.Session.State](../GWBasic/Spec/Session.lean) distinguishes the command
editor, the editor for an `INPUT` reply and a running BASIC program.
The [tokenizer](../GWBasic/Spec/Tokenizer.lean) recognizes reserved words and
inserts the implicit colon before `ELSE`. The [parser](../GWBasic/Spec/Parser.lean)
recognizes the numeric core. [Typed expressions](../GWBasic/Spec/Expression.lean)
read both strings and numbers in the same precedence parser. [Commands](../GWBasic/Spec/Commands.lean)
combines this with the [variable environment](../GWBasic/Spec/Variables.lean)
and [text display](../GWBasic/Spec/Text.lean).
[Control](../GWBasic/Spec/Control.lean), [loops](../GWBasic/Spec/Loops.lean) and
[input](../GWBasic/Spec/Input.lean) store resumable cursors in the session state.
The corresponding quotations are [Branches](../GWBasic/AArch64/Interpreter/Branches.lean),
[Loops](../GWBasic/AArch64/Interpreter/Loops.lean) and
[Input](../GWBasic/AArch64/Interpreter/Input.lean).

```lean
import GWBasic.Spec.Parser
open GWBasic.Spec

#eval tokenize "?a"
#eval parseStatement (tokenize "?a:END")

example : tokenize "?a" = [.keyword .print, .char 'A'] := by rfl

example : parseStatement (tokenize "?a:END") =
    .ok (.print [.number (.variable ⟨'A', .single⟩)], [.keyword .finish]) := by cbv
```

Here `?a:END` contains two statements. The parser returns `PRINT A` and
leaves the tokens for `END` untouched. The variable `A` still has its name.
The interpreter looks up its value when it executes the statement.

| Component | What to read |
|---|---|
| Source | [Source.lean](../GWBasic/Spec/Source.lean) defines `Token`, `Code` and numbered lines. `expand` supplies the spelling for `LIST` and `EDIT`. |
| Tokenization | [Tokenizer.lean](../GWBasic/Spec/Tokenizer.lean) recognizes keywords, shorthand and numeric spellings. `parseInput` distinguishes direct input from a numbered edit. |
| Numbers | [Literal.lean](../GWBasic/Spec/Numeric/Literal.lean) chooses precision. [MBF.lean](../GWBasic/Spec/Numeric/MBF.lean) defines the packed words. [Conversion.lean](../GWBasic/Spec/Numeric/Conversion.lean) converts values. [Format.lean](../GWBasic/Spec/Numeric/Format.lean) generates decimal text. |
| Arithmetic | [Arithmetic.lean](../GWBasic/Spec/Numeric/Arithmetic.lean) selects integer or MBF [addition and subtraction](../GWBasic/Spec/Numeric/Addition.lean) and [multiplication](../GWBasic/Spec/Numeric/Multiplication.lean). [Division.lean](../GWBasic/Spec/Numeric/Division.lean) computes the floating quotient. |
| Storage | [Store.lean](../GWBasic/Spec/Store.lean) keeps numbered lines in order. Each line holds its tokens, including any syntax errors. |
| Syntax | [Syntax.lean](../GWBasic/Spec/Syntax.lean) defines `Statement`, `Expr`, `PrintItem` and line references. |
| Parsing | [Parser.lean](../GWBasic/Spec/Parser.lean) reads one statement. A jump can skip a later error on the same line. |
| Execution | [Execute.lean](../GWBasic/Spec/Execute.lean) calls `parseStatement`, then `executeStatement` matches on the result. Direct commands and stored programs use this same path. |
| Values and output | [Values.lean](../GWBasic/Spec/Values.lean) evaluates expressions and updates scalar variables. [Print.lean](../GWBasic/Spec/Print.lean) emits each item in order, preserving earlier output if a later item fails. |
| Diagnostics | [Syntax.lean](../GWBasic/Spec/Syntax.lean) defines `Diagnostic`. [Control.lean](../GWBasic/Spec/Control.lean) reports the error at the correct line and opens the editor for stored syntax errors. |

For more small examples, see the [tokenizer tests](../Tests/Spec/Tokenizer.lean),
[parser tests](../Tests/Spec/Parser.lean) and [execution tests](../Tests/Spec/Execute.lean).
[The inspection commands](../App/Inspect.lean) use the same tokenizer and edits as the file driver.
`--dump` shows workspace offsets and the [packed representation](../GWBasic/Proofs/Interactive/Encoding.lean)
used by the storage proof.

[Core.loop](../GWBasic/Core/Execution.lean) uses `Program.fix` and issues
`step` before each transition. [The general loop proof](../GWBasic/Proofs/Spec/Productivity.lean)
gives [productivity for every session state](../GWBasic/Proofs/Correctness.lean)
in Lean and Kraken. Even `10 GOTO 10` exposes a step and an interrupt poll on each jump.

[Numeric.lean](../GWBasic/Proofs/Spec/Numeric.lean) proves that a canonical
single survives widening and narrowing bit for bit, that integer conversion
checks the rounded result, and that assignment preserves other variables.
[The division proof](../GWBasic/Proofs/Spec/Division.lean) bounds the quotient
and shows why normalization needs at most one left shift. The
[storage tests](../Tests/Integration/Numeric.lean) inspect the actual bytes
of the three scalar banks and the factors listing after running Kraken.

## How native execution works

[Native.lean](../Native.lean) prints one AArch64 assembly file and passes it to
the Darwin assembler and linker. [Native.program](../GWBasic/AArch64/Native/Session.lean)
joins Kraken quotations for the entire executable, from
[`_main`](../GWBasic/AArch64/Native/Process.lean) through the
[keyboard](../GWBasic/AArch64/Native/Keyboard.lean), [screen](../GWBasic/AArch64/Native/Screen.lean),
[editor](../GWBasic/AArch64/Keyboard/Code.lean) and
[command interpreter](../GWBasic/AArch64/Interpreter/TextMode.lean).
Only the Mach-O section, alignment and export directives surround the
printed quotations. The result links to macOS libSystem. BASIC source
arrives as data at runtime.

The editor types into the first 256 bytes of the workspace. Enter writes
a zero terminator. At the prompt a [quoted parser](../GWBasic/AArch64/Keyboard/Files.lean)
recognizes standalone file commands. The [native file handlers](../GWBasic/AArch64/Native/ProgramFile.lean)
route `LIST` to a temporary file for `SAVE` and keep a workspace snapshot
until every row of a `LOAD` succeeds. The command-line file reader also
submits `RUN` after the last row. Ordinary commands and numbered rows
enter at `Lsubmit` and use the same [scanner](../GWBasic/AArch64/Interpreter/Scanner.lean),
[store](../GWBasic/AArch64/Interpreter/Store.lean) and
[statement dispatcher](../GWBasic/AArch64/Interpreter/Control.lean).

The [literal reader](../GWBasic/AArch64/Interpreter/Literal.lean) packs MBF
values into the token stream. [MBF.lean](../GWBasic/AArch64/Interpreter/MBF.lean)
handles byte access, normalization, decimal scaling and rounding.
[Number.lean](../GWBasic/AArch64/Interpreter/Number.lean) evaluates operands
and stores typed scalars. [Operators.lean](../GWBasic/AArch64/Interpreter/Operators.lean)
manages precedence, comparisons and division. [Addition.lean](../GWBasic/AArch64/Interpreter/Addition.lean)
promotes operands and handles carry, cancellation and overflow.
[Multiplication.lean](../GWBasic/AArch64/Interpreter/Multiplication.lean)
uses `MUL` for single precision and `UMULH` for the high half of a 128-bit
double-precision product. [Format.lean](../GWBasic/AArch64/Interpreter/Format.lean)
supplies decimal digits for both `PRINT` and `LIST`. These Kraken quotations
use integer instructions throughout.

### How the same assembly talks to Kraken and macOS

[TextMode.lean](../GWBasic/AArch64/Interpreter/TextMode.lean) instantiates the
interpreter twice with different [device handlers](../GWBasic/AArch64/Interpreter/Code.lean).

```lean
def textCode := mkInterpreter markers textLanguage
def nativeTextCode := mkInterpreter nativeDevices textLanguage
```

The [PRINT loop](../GWBasic/AArch64/Interpreter/Print.lean) puts a byte
in X0 and calls `bl device_put`. The label lives inside `deviceHandlers`
and contains a single splice.

```lean
  device_put:
    ❰devices.put❱
```

The semantic instance supplies `⸨dir| ret ⸩`. At that PC the
[Kraken runner](../GWBasic/AArch64/Execution.lean) issues a `writeByte`
request and Kraken executes the return. The [console runner](../GWBasic/AArch64/Console.lean)
handles `device_inkey` in exactly the same way, then writes the `pollKey`
reply into X0. Values 0–255 carry a byte, 256 means idle and 257 means
closed. The native splice branches directly to `host_inkey`.

The native instance supplies `⸨dir| b host_put ⸩`.
The [native handler](../GWBasic/AArch64/Native/Devices.lean) appends the byte
to a buffer and returns through X30. A flush saves volatile registers and
calls Darwin's `write`. Statement polls check the interrupt flag or the
remaining step budget in assembly.

### Execution limits and memory

Kraken emits one observable step per interpreter cycle. A text-mode
cycle allows up to 128 × 1,024 × 1,024 instructions. The allowance
includes repeated symbol searches and fractional powers on a full line.
The numeric core uses 5 × 1,024 × 1,024 instructions per cycle. Both
budgets are separate from the fuel used to observe the sessions.

X25 points to the 64 KiB workspace. The byte address calculation uses
`uxth` to wrap offsets at 16 bits. X26 points to 8 KiB for devices and
interpreter state, 64 KiB for temporary byte strings and 4 KiB for emulated
memory entries. Darwin reserves X18, and X29 holds the frame pointer. The native
device code, assembler, linker and OS are outside the Lean proofs.

### Inspect the generated assembly

Inspect the semantic command engine, editor, native assembly or final machine
instructions with these commands.

```sh
lake exe assembly
lake exe assembly --editor
lake exe native --asm
otool -tvV ./bin/gwbasic
```

[Back to the README](../README.md)
