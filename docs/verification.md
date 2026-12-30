# Verification, tests and benchmarks

The [interactive agreement theorem](proof.md) covers every session from boot.
The `verify` command lets you check individual programs and inspect failures.
Use the [test suites](#running-the-tests) to compare terminal output and
the [benchmark](#benchmarking-native-kraken-against-the-lean-spec) to measure execution time.
Run the commands below from the project root.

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

[The session theorem](../GWBasic/Proofs/Text/Session.lean) proves agreement at
every observation depth when the check succeeds. The search limit defaults
to 1,000 cycles per branch. A failed search is inconclusive unless a
distinguishing prefix is found. The checker also looks for such a prefix
using idle polls, no breaks, missing files and failed saves.
[The counterexample theorem](../GWBasic/Proofs/Text/Observation.lean)
shows why a single difference at the canonical fuel disproves agreement.

For text-mode files, `--input KEYS FILE [DEPTH]` reads a
binary or ASCII listing and the keys for one terminating session. Use
`-` as the keys filename to read from stdin. The default limit is 20,000
cycles. The [script theorem](../GWBasic/Proofs/Script.lean) gives `Agree`
for every observation depth under these fixed replies and no interrupts.
The checker compares the two drivers on the decoded rows, including
the actual Kraken CPU. Hitting the limit or a CPU fault fails the check.
The disk decoder, OS drivers and native binary are tested separately.

### Numeric core checks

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

The [checker](../GWBasic/Proofs/Validation.lean) compares requests and
continuations between successive steps. It follows **both** answers to
every `checkBreak`. A branch succeeds when both interpreters finish normally
or a complete pair of states repeats. The repeated pair supplies the
invariant for the loop. A fault or a different request fails the check.

Use `--session` for programs that need `INPUT`. A file-only check would
need to cover every possible answer. For `--session`, each line ending
supplies Enter. The [replay](../GWBasic/Proofs/Replay.lean)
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

[`Proofs.session_correct`](../GWBasic/Proofs/Correctness.lean) proves the corresponding result for a fixed
key sequence. Native linkage and the OS device handlers are tested separately.

### How the numeric core checker reaches Kraken

The checker evaluates the [instruction model](../GWBasic/Proofs/AArch64/Model.lean)
to compare full machine states efficiently. A separate proof connects this
model to Kraken for every input.

1. The [AArch64 editor](../GWBasic/AArch64/Keyboard/Code.lean) reads the
   banner at `0x700` and stores keys starting at `0x600`.
   Its [invariant](../GWBasic/Proofs/AArch64/Keyboard/Invariant.lean) says X19
   points one byte past the active line and the bytes match the
   [Lean editor](../GWBasic/Spec/Keyboard.lean).
2. The [runner](../GWBasic/AArch64/Runner.lean) copies the submitted
   line with a zero terminator. The [scanner](../GWBasic/AArch64/Interpreter/Scanner.lean)
   builds tokens on a staging page. [Stored lines](../GWBasic/AArch64/Interpreter/Store.lean)
   start at byte 1024. Each record has a little-endian 16-bit line number,
   token bytes and a zero terminator.
3. The [instruction model](../GWBasic/Proofs/AArch64/Semantics.lean) uses
   sparse registers and memory. Kraken uses `Instr.interp` on its full
   machine state. [Checked.lean](../GWBasic/AArch64/Checked.lean)
   validates instruction forms, fallthroughs, branches and returns.
   Lean's kernel checks that the linked quotation passes validation.
   [Layout.lean](../GWBasic/Proofs/Interactive/Layout.lean) checks the addresses,
   instructions and device labels used in the input proofs.
   [Site.lean](../GWBasic/Proofs/Interactive/Site.lean) resolves instruction
   addresses from the linked quotation. For example, `pc%L.sumInt_4`
   denotes the instruction four bytes after `sumInt`. Inserting code
   before a label moves the corresponding proof references with it.
   Reordering instructions inside a block still requires checking its offsets.
   [CPU.rule_supported](../GWBasic/Proofs/AArch64/Checked.lean) proves that each
   accepted instruction has a simulation rule.
   [CPU.transition_correct](../GWBasic/Proofs/AArch64/Transition.lean) proves matching
   effects, preservation of the state relation and freedom from CPU faults.
4. [AArch64.runKraken_eq_model](../GWBasic/Proofs/AArch64/Correctness.lean)
   and [AArch64.File.runKraken_eq_model](../GWBasic/Proofs/AArch64/Batch.lean)
   give equality of the model and Kraken effect trees at equal fuel.

[Tests/AArch64/BadPrint.lean](../Tests/AArch64/BadPrint.lean) changes one instruction in a
test copy of the quotation. [The regression test](../Tests/Integration/Batch.lean)
checks that this copy prints `53` for `PRINT 42` while the Lean spec
still prints `42`.

## Running the tests

The [CI workflow](../.github/workflows/ci.yml) runs on pushes to `main`,
pull requests and manual runs. Linux builds the Lean proofs and tools,
runs the tests and verifies an interactive session and a silent loop.
The [architecture test](../Tests/Architecture.lean) checks module boundaries
and audits the axioms used by `interpreter_correct`.

On Apple Silicon, CI assembles the native interpreter and compares all
three runners against recorded PC-BASIC results. It also checks both menus
of [IBM’s MORTGAGE.BAS](mortgage.md). The workflow downloads the sample
from a fixed archive revision and verifies its SHA-256 checksum.

Run the portable checks locally with these commands.

```sh
lake build --wfail GWBasic gwbasic assembly native verify bench
lake test --wfail
lake exe verify --text-session examples/session.txt
lake exe verify examples/silent.bas
lake exe compare_session
lake exe compare_pcbasic
```

[CompareSession.lean](../CompareSession.lean) compares both interactive CLIs
with [43 recorded PC-BASIC sessions](../Tests/Transcripts.lean) covering 490
input lines, including exact numeric padding and CRLF. To check a live
PC-BASIC installation or exercise the full 60,300-byte program store, run
these optional checks.

```sh
lake exe compare_session --pcbasic /absolute/path/to/pcbasic
lake exe compare_session --pcbasic /absolute/path/to/pcbasic --numeric
lake exe compare_session --capacity
```

The optional `--numeric` run takes [871 additional commands](../Tests/NumericInputs.lean)
through exponent limits, rounding boundaries, conversions, arithmetic and diagnostics.
It obtains the expected bytes directly from PC-BASIC.

On Apple Silicon, pass the path to the same built interpreter to both
suites. The file suite also replaces a listing on disk between runs.

```sh
lake exe native
lake exe compare_session --native ./bin/gwbasic
lake exe compare_pcbasic --native ./bin/gwbasic
```

The [Lean comparison script](../ComparePCBasic.lean) checks both command-line
backends against 144 [recorded PC-BASIC cases](../Tests/PCBasic.lean). It
compares display output, diagnostics and exit status without requiring a
local PC-BASIC installation. `lake test` also tokenizes the 42 BASIC programs
in the [compatibility notes](GW-BASIC.md).

## Benchmarking native Kraken against the Lean spec

On Apple Silicon, run `lake exe bench`. The [Lean benchmark](../Bench.lean)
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

[Back to the README](../README.md)
