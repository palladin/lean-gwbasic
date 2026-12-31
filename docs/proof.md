# Interactive agreement

The [main theorem](../GWBasic/Proofs/Text/Simulation.lean#L219) has no premises.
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

[The simulation](../GWBasic/Proofs/Simulation.lean) matches each request
and proves that **every possible reply** leads to related states. The
relation covers the prompt, direct and stored statements, listings and
suspended input. A machine fault cannot match a successful transition.

`Text.interpreter_correspond` gives explicit fuel bounds. At depth `n`,
any two fuel budgets of at least `n` yield complete, equal prefixes.
Equal budgets give identical effect trees, including remaining fuel at a
leaf. This also covers a session that never terminates. The
[architecture test](../Tests/Architecture.lean) checks that the proof uses
only `propext`, `Classical.choice` and `Quot.sound`.

The endpoints are the two effect trees. The proof covers requests to
read and write files and the responses they receive. OS file handling,
terminal escape decoding and execution of the linked native binary are
tested separately. Agreement concerns the implemented text-mode language.
Compatibility with GW-BASIC 3.23 is a [separate question](GW-BASIC.md).

## What `Agree` means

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

For example, `10 GOTO 10` never prints. Each jump still exposes a `step`
and a break poll. The proof compares these requests even on a branch
where execution continues forever.

- [Program.lean](../GWBasic/Core/Program.lean) defines typed effect trees,
  recursion with a shared fuel budget and the visible run result. The
  [monad laws](../GWBasic/Proofs/Core/Program.lean) use the private fuel representation.
- [Observation.lean](../GWBasic/Core/Observation.lean) defines finite
  observations, completeness, and agreement under independent budgets.
- [Tests/Core/Program.lean](../Tests/Core/Program.lean) checks fuel sharing, reply-dependent behavior,
  agreement under different fuel budgets, and silent divergence.

## From boot to the next command

[The loader proof](../GWBasic/Proofs/Text/Loader.lean) verifies both entry
vectors and every device marker in the text-mode quotation. The shared
loader indexes UTF-8 label names with a [provably injective encoding](../GWBasic/Proofs/AArch64/Labels.lean).
[The editor proof](../GWBasic/Proofs/Text/Boot.lean) connects boot to every
possible first submission.
Each submitted line must fit in the editor and contain printable ASCII.
The comparison continues through all later commands, break replies and
keyboard polls, file contents and save results. The proof covers arbitrary
editing before Enter, including
a full buffer, backspace, EOF and sessions that never submit a line.

[The transfer proof](../GWBasic/Proofs/Text/Submission.lean) covers the input
buffer, its terminating zero and preservation of the rest of the mapped
workspace. [The entry proof](../GWBasic/Proofs/Text/Entry.lean) follows the
first ordinary line through 11 actual instructions. The CPU saves the stack pointer
and skips both input continuations, reaching PC 48 before the stack reset.
No external event occurs in these 11 instructions.

[The dispatch proof](../GWBasic/Proofs/Text/Dispatch.lean) starts at any
represented prompt and covers every line sent to the BASIC command vector.
Blank lines and invalid line numbers return to the editor with exactly
the specified output. For direct commands and numbered lines, the
[scanner proof](../GWBasic/Proofs/Text/Packing.lean) checks each token,
including the 28 additional reserved words, decimal conversion and
overflow messages. The [mode selection proof](../GWBasic/Proofs/Text/Select.lean)
checks the final zero byte, skips leading spaces and reaches either
`statement` or `edit` with the exact remaining machine fuel.

[The numbered-line proof](../GWBasic/Proofs/Text/Saved.lean) follows the
edit through the next keyboard request. [Record sizing](../GWBasic/Proofs/Text/RecordSize.lean)
matches the specification's `textSize` to the stored bytes, including
keywords inside strings, comments and DATA fields. [Table.edit](../GWBasic/Proofs/Text/Table.lean)
proves that insertion, replacement and deletion preserve the correspondence
and ordering of the two listings. Missing-line and memory errors preserve
the workspace. A successful edit [resets variables](../GWBasic/Proofs/Text/Scalars.lean)
and DEF SEG while preserving POKEs, width and the function-key bar.

## Statements and control flow

[Direct dispatch](../GWBasic/Proofs/Text/Statement/Direct.lean) follows the
separator loop and the [branch table](../GWBasic/Proofs/Text/Statement/Branches.lean)
to the handler selected by the first token. The table proof checks all
256 byte values. The [handler entry lemmas](../GWBasic/Proofs/Text/Statement/Handler.lean)
supply the same cursor, source, machine state and budget guarantees for a
command at the prompt and a statement in a stored program. The
[case split](../GWBasic/Proofs/Text/Simulation.lean) checks both modes
together for each handler.

[End of line](../GWBasic/Proofs/Text/Statement/EndLine.lean)
covers comments and skipped `ELSE` arms. The [standalone command proof](../GWBasic/Proofs/Text/Statement/Exit.lean)
follows `END`, `NEW`, `STOP` and `SYSTEM` through the prompt or exit,
including the syntax error for unexpected arguments. The
[`CHAIN` proof](../GWBasic/Proofs/Text/Statement/Chain.lean) accounts for
the file error in the current environment. [DATA](../GWBasic/Proofs/Text/Statement/Data.lean)
visits literal fields, including quoted colons. A statement on the same
line resumes on the corresponding suffix in [direct](../GWBasic/Proofs/Text/Statement/Advance.lean)
or [stored](../GWBasic/Proofs/Text/Control/Advance.lean) execution.

[Line references](../GWBasic/Proofs/Text/Control/Reference.lean) are read
from packed bytes and matched against the source parser. [GOTO](../GWBasic/Proofs/Text/Control/GoTo.lean)
can enter a record, report an undefined line, or, in stored execution,
[reuse the current record](../GWBasic/Proofs/Text/Control/Restart.lean).
Strict ordering justifies that shortcut. [RUN and RUN n](../GWBasic/Proofs/Text/Control/RunAction.lean)
clear variables and frame depth before entering the program.
[The break proof](../GWBasic/Proofs/Text/Control/Stored.lean) covers both
replies to the request before a stored statement. With no active frames,
[RETURN and NEXT](../GWBasic/Proofs/Text/Control/Underflow.lean) check the
stack byte and report the missing GOSUB or FOR before reading arguments.

### Display, defaults and storage

[KEY](../GWBasic/Proofs/Text/Screen/Key.lean) checks whole names and changes
the visibility flag before testing for trailing characters. The proof
covers a syntax error after the flag has changed. [CLS](../GWBasic/Proofs/Text/Screen/Clear.lean)
without an argument reads the flag and either calls the clear-screen
device or emits the terminal escape sequence. Both paths return to the
same [statement boundary](../GWBasic/Proofs/Text/Control/Completion.lean).

[DEFDBL](../GWBasic/Proofs/Text/Defaults/Command.lean) checks each letter and
updates the inclusive range of type bytes. A bad second endpoint leaves
the entire range untouched. An error after a comma keeps earlier ranges.
For example, `DEFDBL A-LEN` leaves A unchanged and `DEFDBL A,LEN` makes A
double. Both report a syntax error because `LEN` is a reserved name.

[CLS with an argument](../GWBasic/Proofs/Text/Screen/Call.lean) and
[RUN with a filename](../GWBasic/Proofs/Text/Expression/File.lean) reduce to
the [same expression call](../GWBasic/Proofs/Text/Expression/Call.lean).
Given the returned value and cursor, Lean checks the `CLS` conversion,
range checks, optional comma, and the order of the screen effect and
any error. For `RUN` it checks the type tag and the length byte in
the string temporary. The environment reports `Bad file number` for
an empty filename and `File not found` for a nonempty one.

[DEF SEG](../GWBasic/Proofs/Text/Segment/Command.lean) checks the `SEG`
marker, the optional expression and the 16-bit conversion. The assembly
stores zero for the default segment and one plus the unsigned value for
an explicit segment. The proof checks this write before the final
syntax check, so a trailing error preserves the selected segment.

[DIM](../GWBasic/Proofs/Text/Dimension/Command.lean) checks successive
array declarations, including duplicates and exhaustion of the shared
workspace. [POKE](../GWBasic/Proofs/Text/Poke/Command.lean) checks both
updates to an existing byte and insertion of a new address.
[Assignments](../GWBasic/Proofs/Text/Assignment/Command.lean) with or
without `LET` resolve the destination before evaluating the right-hand
side. New bindings created by that evaluation leave the selected cell
in place. The proof follows the numeric or string write and checks that
the other cells keep their values.

## Expressions and arithmetic

[Expression induction](../GWBasic/Proofs/Text/Expression/Read.lean) uses
the parser's local depth and separately accounts for the number of
instructions executed. The [operand proof](../GWBasic/Proofs/Text/Expression/First.lean)
covers packed numbers, decimal and radix digits, quoted strings, all
`INKEY$` replies, syntax errors, unary signs, groups and the conversions
`CINT`, `CSNG` and `CDBL`. Each recursive call stops at the operator
that belongs to its caller. The caller pops its own tag. For instance,
`2^+3^2` evaluates to 512 because the unary plus waits for the second
power, while `2^3^2` evaluates to 64.

[Expression.correct](../GWBasic/Proofs/Text/Expression/Correct.lean)
combines the induction with [all nine built-ins](../GWBasic/Proofs/Text/Expression/Names.lean)
and [variable reads](../GWBasic/Proofs/Text/Expression/Symbols/Variable.lean).
The proof follows nested arguments on the AArch64 stack, checks array
bounds and proves [heap lookup and allocation](../GWBasic/Proofs/Text/Expression/Symbols/Heap/Correct.lean)
against the stored names, dimensions and cells.

[Binary expressions](../GWBasic/Proofs/Text/Expression/Binary/Resume.lean)
use the same induction. The proof checks operator decoding, including
two-character comparisons, and the precedence decision. It follows
the [push](../GWBasic/Proofs/Text/Expression/Binary/Push.lean), evaluates
the right operand and [restores](../GWBasic/Proofs/Text/Expression/Binary/Restore.lean)
the left operand. A saved string index points to a slot that survives
the nested call. Lean checks [string operations](../GWBasic/Proofs/Text/Expression/Binary/Strings/Correct.lean),
[arithmetic](../GWBasic/Proofs/Text/Expression/Binary/Arithmetic.lean) and
[logical operators](../GWBasic/Proofs/Text/Expression/Binary/Logic/Correct.lean).
For `AND` and `OR` the machine converts the left operand first. This
explains why `40000 AND "A"` reports overflow, while `1 AND "A"` reports
a type mismatch.

[Exponentiation](../GWBasic/Proofs/Text/Expression/Binary/Power/Correct.lean)
selects the algorithm by the type of the exponent. The
[integer loop](../GWBasic/Proofs/Text/Expression/Binary/Power/Integer/Loop.lean)
rounds each square and product and stops on the first overflow.
The [real path](../GWBasic/Proofs/Text/Expression/Binary/Power/Floating.lean)
converts both operands, saves the base and signs on the physical stack,
and computes the fractional part with successive square roots. The proof
accounts for each conversion warning, every bit of the square roots and
reciprocal, and the final truncation to single precision.

The [text operator stack](../GWBasic/Proofs/Text/Expression/Top.lean)
starts at offset 64,000. A pending sign or group uses one byte, and a
binary operator with its saved operand uses at most eleven bytes for
at least two source tokens. The invariant bounds the stack at 1,402
bytes on a 255-character line. The formatter and native disk loader
share the output address 65,408, above the stack, so `STR$` can format
a number while earlier operands are still live.

## Listing, editing and files

[Row rendering](../GWBasic/Proofs/Text/Listing/Render.lean) proves that the
machine emits the source listing from each packed row. [EDIT capture](../GWBasic/Proofs/Text/Listing/Accept.lean)
keeps the first 255 bytes and starts the keyboard with that exact line.
[Stored syntax correction](../GWBasic/Proofs/Text/Listing/Correction.lean)
combines the diagnostic, line number, stack restoration, prompt, search,
and prefill. The proof uses the failing record's position to rule out
the missing-line branch. [EDIT](../GWBasic/Proofs/Text/Listing/EditCommand.lean)
handles explicit line references and the current line in either execution mode.
[LIST](../GWBasic/Proofs/Text/Listing/Command.lean) selects the same rows for
every range. [Its poll proof](../GWBasic/Proofs/Text/Listing/Resume.lean)
covers continuing, updating the current line and stopping with a break at
the location of the LIST command.

[The simulation rule](../GWBasic/Proofs/Text/Simulation.lean) uses these
results at each prompt and handles keyboard editing during `INPUT` and
`LINE INPUT`. [The device proof](../GWBasic/Proofs/Text/Devices.lean)
covers the submission branch and the `BL` and `RET` at each marker.
Every `device_inkey` reply reaches the next instruction with the reply
in X0 and the return address in X30.

The [file command proof](../GWBasic/Proofs/Text/Files/Command.lean) reduces
`LOAD` and `SAVE` to the ordinary command simulation. It covers every
file reply, including arbitrary source text. [LOAD](../GWBasic/Proofs/Text/Files/Load.lean)
starts with `NEW`, applies the accepted rows and rolls back on the first
error. [SAVE](../GWBasic/Proofs/Text/Files/Listing.lean) follows `LIST`
through every row and proves that the bytes sent to the device match
the specification, without the final prompt.

## Screen and keyboard input

[The screen command proof](../GWBasic/Proofs/Text/Terminal/Command.lean)
covers `SCREEN`, `COLOR`, `WIDTH` and `LOCATE`. The [argument reader](../GWBasic/Proofs/Text/Terminal/Loop.lean)
preserves omitted fields and checks the order of expression effects and
errors. For example, an invalid background color can follow a successful
foreground change. Both interpreters emit the same bytes before the error.

[LINE INPUT](../GWBasic/Proofs/Text/LineInput/Command.lean) checks the optional
quoted prompt and resolves a string target before accepting input. The
[answer proof](../GWBasic/Proofs/Text/LineInput/Arrival.lean) covers every
legal editor line, including empty and 255-byte answers. The machine
stores the answer in the selected cell before checking the saved cursor
for a statement delimiter or a trailing syntax error.

[INPUT](../GWBasic/Proofs/Text/NumericInput/Command.lean) validates the
targets and emits the same prompt for direct and stored commands.
The [reply proof](../GWBasic/Proofs/Text/NumericInput/Receive.lean) covers
normalization, tokenization and warnings. The [first pass](../GWBasic/Proofs/Text/NumericInput/Row.lean)
validates the whole row without writing any variable. A malformed field
restarts the original prompt. The [second pass](../GWBasic/Proofs/Text/NumericInput/Commit.lean)
converts and stores each accepted value in order. If a later conversion
fails, earlier assignments remain in effect.

## Loops and formatted output

[FOR](../GWBasic/Proofs/Text/Loop/For.lean) checks the counter, evaluates and
converts the start, limit and optional step in order, and searches for
the matching `NEXT`. The proof covers nested loops, a missing `NEXT`,
and skipping a loop whose counter already exceeds its limit in the
direction of the step.

[NEXT](../GWBasic/Proofs/Text/Loop/Next.lean) searches the control stack by
[comparing source positions](../GWBasic/Proofs/Text/Loop/Position.lean).
A matching frame supplies the counter, bound and stride. The proof covers
the increment, overflow, the limit test and comma-separated counter lists.

[PRINT](../GWBasic/Proofs/Text/Print/Command.lean) uses one list loop for
both direct and stored commands. The proof covers [numeric values](../GWBasic/Proofs/Text/Print/Number.lean),
strings, CP437 display, `SPC`, comma zones, semicolons and line endings
at either screen width.

[PRINT USING](../GWBasic/Proofs/Text/Print/Using/Command.lean) checks the
mask expression, rejects invalid fields and preserves the mask across
each subsequent expression. The [formatter](../GWBasic/Proofs/Text/Print/Using/Value.lean)
proves rounding, sign, padding and the `%` overflow marker for integer,
single and double values. The [list proof](../GWBasic/Proofs/Text/Print/Using/Values.lean)
combines both literal margins and the number into one display item,
including wrapping and the effect of a trailing separator.

## The numeric core

The [numeric core theorem](../GWBasic/Proofs/Interactive/Interpreter.lean)
`GWBasic.Proofs.interpreter_correct` covers the earlier
`Spec.Session.run` and `AArch64.runKraken` pair.
For that core, the [statement proof](../GWBasic/Proofs/Interactive/Control.lean)
covers every supported token. [GOSUB](../GWBasic/Proofs/Interactive/Control/GoSub.lean)
and [RETURN](../GWBasic/Proofs/Interactive/Control/ReturnSub.lean) cover direct
and stored calls, quoted delimiters, comments, stack overflow and unwinding
past loop frames.

[FOR](../GWBasic/Proofs/Interactive/Loop/Header.lean) evaluates the start,
bound and optional step before assigning the counter. Its
[search](../GWBasic/Proofs/Interactive/Loop/Locate.lean) follows packed records
to the matching `NEXT`. [NEXT](../GWBasic/Proofs/Interactive/Loop/Seek.lean)
checks the source position, increments the counter in its declared type,
then resumes the saved statement or exits the loop. The proof covers
nested loops, `NEXT J,I`, exhausted ranges, overflow and unmatched frames.

The [INPUT prompt](../GWBasic/Proofs/Interactive/Input/Command.lean) and
[reply handler](../GWBasic/Proofs/Interactive/Input/Receive.lean) cover custom
prompts, normalization, tokenization, scanner warnings, and restoring
the suspended statement. [Both passes](../GWBasic/Proofs/Interactive/Input/Pass.lean)
are checked. The first validates the entire row without writing to memory.
The second converts and assigns each field in order.

The proof uses [one relation](../GWBasic/Proofs/Interactive/Commands.lean) at
each session boundary. At the prompt, the editor states coincide and the
machine holds the BASIC workspace. When a program is running, the machine
must be ready to [resume the same action](../GWBasic/Proofs/Interactive/Control/Resume.lean).
While waiting for an `INPUT` answer, the relation also identifies the saved
statement and destination variables. The keyboard proof covers all replies.
Submission and resumption use the same
[statement dispatcher](../GWBasic/Proofs/Interactive/Control.lean).

[`interpreter_correspond`](../GWBasic/Proofs/Interactive/Interpreter.lean)
gives equality of effect trees at equal fuel. With independent budgets
`f ≥ n ∧ g ≥ n`, the first `n` observations agree and are complete.
[Lean examples](../Tests/Proofs/Simulation.lean) check both implications.
[Branch.lean](../GWBasic/Proofs/Interactive/Branch.lean) proves unconditionally
that any discrepancy would have a finite witness consisting of keys,
break replies and an observation depth.

The [expression proof](../GWBasic/Proofs/Interactive/Expression/Atom.lean) connects
the parser and evaluator to the assembly routines used by
[`PRINT`](../GWBasic/Proofs/Interactive/Print/Command.lean),
[`RUN`](../GWBasic/Proofs/Interactive/Expression/Run.lean),
[`CLS`](../GWBasic/Proofs/Interactive/Expression/Clear.lean),
[`IF`](../GWBasic/Proofs/Interactive/Control/If.lean),
[`FOR`](../GWBasic/Proofs/Interactive/Loop/Header.lean) and
[assignment with or without `LET`](../GWBasic/Proofs/Interactive/Assignment/Command.lean).

### Selected results

| Kernel-checked result | Scope |
| --- | --- |
| [`loop_stable`](../GWBasic/Proofs/Stability.lean) | For depth `n`, every fuel budget of at least `n` gives the same prefix of a given loop. |
| [`Conditional.correct`](../GWBasic/Proofs/Interactive/Control/If.lean) | The conditional statement selects the correct arm, including nested `IF` and line targets, given syntax correction. |
| [`Prompt.submit`](../GWBasic/Proofs/Interactive/Storage.lean) | Every valid editor line reaches Kraken memory with a final zero byte, preserving the stored program and variables. |
| [`Entry.submission_correct`](../GWBasic/Proofs/Interactive/Language.lean) | Every submission at a represented prompt returns to editing or enters tokenization with the correct number and source suffix. |
| [`keyword_lookup`](../GWBasic/Proofs/Interactive/Keywords.lean) | For every candidate word, the two keyword tables agree on the token byte and the scanner mode. |
| [`Scan.tokenize`](../GWBasic/Proofs/Interactive/Tokenizer.lean) | The scanner stages the source tokens, with matching numeric payloads, line references and overflow warnings. |
| [`Store.edit_matches`](../GWBasic/Proofs/Interactive/Store.lean) | All numbered edits preserve the workspace representation and line ordering. Deleting a missing line and exceeding program capacity report the same errors and leave the workspace intact. |
| [`Arithmetic.reduce`](../GWBasic/Proofs/Interactive/Addition/Reduce.lean) | Each addition, subtraction or multiplication produces the specified typed value and any overflow warning. |
| [`Expression.operators`](../GWBasic/Proofs/Interactive/Expression/Reduce.lean) | Operator stack pushes, reductions and exits, including division, `MOD`, comparisons and numeric warnings. |
| [`Expression.chain`](../GWBasic/Proofs/Interactive/Expression/Chain.lean) | The operator stack implements precedence, left association, grouped subexpressions and diagnostics. |
| [`Format.format`](../GWBasic/Proofs/Interactive/Format/Render.lean) | For every packed single or double, the assembly writes the same magnitude text as the spec and reports its byte count. |
| [`Listing.renderLine`](../GWBasic/Proofs/Interactive/Listing/Numbers.lean) | The line writer emits the expanded source for `LIST` and captures the editable prefix for `EDIT` and automatic correction. |
| [`session_correct`](../GWBasic/Proofs/Correctness.lean) | A successful script check gives `Agree` for all break replies and observation depths. |

For example, the [line-number proof](../GWBasic/Proofs/Interactive/Digits.lean)
tracks the scanner in X4 and the end of the last accepted digit in X19.
In `1 0   PRINT 42` the embedded space belongs to the number 10. Only
one space after the zero is a separator, leaving two in the stored text.
For `65530`, [the diagnostic proof](../GWBasic/Proofs/Interactive/Diagnostic.lean)
follows the actual device calls through `Syntax error\r\nOk\r\n` and the
return to a fresh editor.

## Checking the proof

To replay the proof library and its dependencies in a fresh Lean kernel
environment, run the following from the project root.

```sh
lake build GWBasic.Proofs
lake env leanchecker --fresh --verbose GWBasic.Proofs
```

See [verification and tests](verification.md) for checking a specific
session, a BASIC file or the native executable.

[Back to the README](../README.md)
